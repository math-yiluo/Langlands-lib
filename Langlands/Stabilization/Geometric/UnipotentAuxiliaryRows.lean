import Langlands.Stabilization.Geometric.UnipotentAuxiliaryFormula
import Langlands.Stabilization.Geometric.UnipotentRowAdjustments

/-! # Auxiliary row comparisons with independently normalized factors -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric Filter Topology
open Langlands.Stabilization.Geometric.RegularOrbit
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global

open TransferRow

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}
    {T T' : TransferSetup R ζ} {E : TransferData T} {P : T.ProductFormula} {a : T.BasePoint}

/-- The normalization at one rational base point suffices at every base point. -/
theorem TransferData.Normalization.rebase (hl : E.Normalization P a) (c : T.BasePoint) :
    E.Normalization P c := by
  refine ⟨?_,fun v hv => hl.value_eq_canonical hv _,?_⟩
  · intro v x
    rw [hl.compare v x,hl.compare v (c.atPlace v),P.cocycle v x (c.atPlace v),mul_assoc]
  · have hr : S.ramified.Finite := E.exceptional.finite_toSet.subset E.good.admissible
    have hV : S.IsAdmissible hr.toFinset := by
      intro v hv
      exact hr.mem_toFinset.mpr hv
    have he := hl.factorAt_eq hr.toFinset hV a c.toAdelicPair
    have hg : P.absolute a c.toAdelicPair = (P.pairing c)⁻¹ := by
      unfold TransferSetup.ProductFormula.absolute
      rw [P.formula,div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]
    rw [hg,hr.coe_toFinset] at he
    conv_lhs => rw [← hr.coe_toFinset,finprod_mem_coe_finset]
    exact he

namespace TransferSetup.WeightedPullback

variable {m : T'.aux.Map T.aux} (L : WeightedPullback m)
    (hs : Realization.Auxiliary.StronglyRegularStatement (F := F))

local notation "U" => T'.withSource T.sourceLevels

variable (Y : TransferData (T'.withSource T.sourceLevels))
    (hw : ∀ b : (T'.withSource T.sourceLevels).BasePoint, (∏ᶠ v, L.multiplier v (b.atPlace v)) = 1)
    {E' : TransferData (T'.withSource T.sourceLevels)} {b : (T'.withSource T.sourceLevels).BasePoint}
    {V : Finset (Place F)} (hV : S.IsAdmissible V)
    (hl : E.Normalization P a) (hr : E'.Normalization (L.pullFormula hs Y hw P) b)

/-- The source point itself gives a lift in either direction. -/
def finer (hs : Realization.Auxiliary.StronglyRegularStatement (F := F)) (m : T'.aux.Map T.aux)
    (E : TransferData T) (E' : TransferData (U)) (v : Place F) (z : ((U).locus v).regular) :
    OrbitMap E.matrix E'.matrix v (rowMap hs m v z) z where
  lift p _ := p
  image p hp := (image_rowMap_iff hs m v z p).mp hp
  classes _ _ _ _ := Iff.rfl
  covers p hp := ⟨p,(image_rowMap_iff hs m v z p).mpr hp,LocalTestData.Conjugate.refl p⟩

def coarser (hs : Realization.Auxiliary.StronglyRegularStatement (F := F)) (m : T'.aux.Map T.aux)
    (E : TransferData T) (E' : TransferData (U)) (v : Place F) (z : ((U).locus v).regular) :
    OrbitMap E'.matrix E.matrix v z (rowMap hs m v z) where
  lift p _ := p
  image p hp := (image_rowMap_iff hs m v z p).mpr hp
  classes _ _ _ _ := Iff.rfl
  covers p hp := ⟨p,(image_rowMap_iff hs m v z p).mp hp,LocalTestData.Conjugate.refl p⟩

/-- The correction for the finer comparison is the character at the
base point, independent of both systems of absolute factors. -/
def adjustment : Reference.Adjustment
    (Reference.ofNormalization (hl.rebase (projectBase hs m b)) hV)
    (Reference.ofNormalization hr hV) where
  χ v := L.multiplier v (b.atPlace v)
  product := by
    apply Reference.correction _ _ _ _ _ _ (fun _ _ => rfl)
    change Tendsto _ _ (𝓝 (P.pairing (projectBase hs m b) / P.pairing (projectBase hs m b)))
    rw [div_self']
    have hf := L.finite_multiplier Y b.toAdelicPair
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop hf.toFinset] with W hW
    exact (hw b).symm.trans (finprod_eq_prod_of_mulSupport_toFinset_subset _ hf hW)

theorem along_finer (v : Place F) (z : ((U).locus v).regular) :
    (L.adjustment hs Y hw hV hl hr).Along (finer hs m E E' v z) (L.scalar v z) := by
  intro p hp
  let x : (U).Pair v := ⟨z,p,(image_rowMap_iff hs m v z p).mp hp⟩
  let y := P.relative v (projectPair hs m v x) ((projectBase hs m b).atPlace v)
  change (L.multiplier v x : ℂ) * (y : ℂ) = (L.multiplier v (b.atPlace v) : ℂ) *
    ((L.multiplier v x / L.multiplier v (b.atPlace v) * y : ℂˣ) : ℂ)
  rw [← Units.val_mul,← Units.val_mul,← mul_assoc,mul_div_cancel]

theorem along_coarser (v : Place F) (z : ((U).locus v).regular) :
    (L.adjustment hs Y hw hV hl hr).symm.Along (coarser hs m E E' v z) (L.scalar v z)⁻¹ :=
  (L.along_finer hs Y hw hV hl hr v z).reverse (L.χ v z.val.2.val).ne_zero
    (fun p _ => LocalTestData.Conjugate.refl p)

include hr hl hV in
/-- No adelic extension condition on the varying matching pairs. -/
theorem factorAt_pull (x : ∀ v, (U).Pair v) :
    E'.factorAt V x = (∏ v ∈ V, L.multiplier v (x v)) *
      E.factorAt V (fun v => projectPair hs m v (x v)) := by
  let c := projectBase hs m b
  let l := Reference.ofNormalization (hl.rebase c) hV
  let r := Reference.ofNormalization hr hV
  let u := L.adjustment hs Y hw hV hl hr
  have hp : (∏ v ∈ V, r.base v) = (∏ v ∈ V, u.χ v) * (∏ v ∈ V, l.base v) := by
    rw [r.product,l.product,u.product,div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]
  let ρ := fun v => P.relative v (projectPair hs m v (x v)) (c.atPlace v)
  have e : E.factorAt V (fun v => projectPair hs m v (x v)) =
      (∏ v ∈ V, ρ v) * (∏ v ∈ V, l.base v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (hl.rebase c).compare v _
  have e' : E'.factorAt V x = ∏ v ∈ V, L.multiplier v (x v) / u.χ v * ρ v * r.base v :=
    Finset.prod_congr rfl fun v _ => hr.compare v _
  rw [e,e',Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_div_distrib,hp,
    mul_mul_mul_comm _ _ (∏ v ∈ V, u.χ v),div_mul_cancel]

end TransferSetup.WeightedPullback
end Langlands.Endoscopy.Global
