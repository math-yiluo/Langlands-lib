import Langlands.Endoscopy.SimultaneousTransfer.NormTargetRegular
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerNorm
import Langlands.Endoscopy.SimultaneousTransfer.LeviStrong
import Langlands.Stabilization.Geometric.Descent.CocharacterLift
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # Regularity of auxiliary lifts of strong norms -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F]

namespace Auxiliary
variable {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

theorem centralQuotient : Langlands.Stabilization.Geometric.Descent.CentralQuotient E.i E.π :=
  ⟨E.induced, E.closed, E.central, E.quotient, E.upstairs.isConnectedReductive,
    E.downstairs.isConnectedReductive⟩

private theorem range_le_centralizer {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ J) (t : rationalPoints T.toGrp) :
    SubgroupFunctor.range j ≤ J.pointCentralizer (t ≫ j.hom.hom) := by
  intro U x hx
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  rw [mem_pointCentralizer, ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- If the full centralizer lies in a closed torus, then it equals that torus,
which is necessarily maximal. -/
private theorem maximal_of_centralizer_le {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ J) (ht : IsTorus T.toGrp) (hj : IsClosedSubgroup j)
    (s : rationalPoints J) (hle : J.pointCentralizer s ≤ SubgroupFunctor.range j) :
    IsMaximalTorus j ∧ SubgroupFunctor.range j = J.pointCentralizer s := by
  have hs : s ∈ (J.pointCentralizer s).carrier (Over.mk (𝟙 _)) := by
    rw [mem_pointCentralizer]
    change s * (𝟙 _ ≫ s) = (𝟙 _ ≫ s) * s
    rw [Category.id_comp]
  obtain ⟨t, ht'⟩ := SubgroupFunctor.mem_range.mp (hle _ hs)
  have he : SubgroupFunctor.range j = J.pointCentralizer s := by
    refine le_antisymm ?_ hle
    rw [← ht']
    exact range_le_centralizer j t
  refine ⟨⟨ht, hj, ?_⟩, he⟩
  intro T' j' f _ hj' hf
  have he' : SubgroupFunctor.range j' = J.pointCentralizer s := by
    refine le_antisymm ?_ ?_
    · rw [← ht', ← hf, Grp.comp_hom_hom, ← Category.assoc]
      exact range_le_centralizer j' _
    · rw [← he, ← hf]
      intro U x hx
      obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      exact SubgroupFunctor.mem_range.mpr ⟨a ≫ f.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
  have h : (J.pointCentralizer s).IsRepresentedBy j := ⟨hj.mono_overHom, he⟩
  have h' : (J.pointCentralizer s).IsRepresentedBy j' := ⟨hj'.mono_overHom, he'⟩
  have : Mono j' := (Grp.forget _).mono_of_mono_map hj'.mono_overHom
  have hfe : f = (h.isoOfIsRepresentedBy h').hom := by
    apply (cancel_mono j').mp
    exact hf.trans (h.isoOfIsRepresentedBy_hom_comp h').symm
  rw [hfe]
  infer_instance

open private TransitionDensity.regular_of_centralizer
  from Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A geometrically inner twist is regular when its full fixed subgroup is
contained in a torus. -/
private theorem regular_of_fixed_le {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : rationalPoints J) (j : T.toGrp ⟶ J) (ht : IsTorus T.toGrp) (hj : IsClosedSubgroup j)
    (hle : endomorphismFixedSubgroup (adjointAt φ q).hom ≤ SubgroupFunctor.range j)
    (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ) : Nonempty (RegularModel φ q) := by
  obtain ⟨t, ht'⟩ := hφ
  let s := baseChangeBasePoint (toAlgebraicClosure F) J q * t
  have hs : ((bc).mapIso (adjointAt φ q)).hom = (((bc).obj J).innerIso s).hom := by
    unfold s
    rw [Functor.mapIso_hom, adjointAt, Iso.trans_hom, Functor.map_comp, ← Functor.mapIso_hom, ht',
      baseChange_innerIso_hom, innerIso_mul_hom]
  have hrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have hb := SubgroupFunctor.baseChange_mono (toAlgebraicClosure F) hle
  rw [← FiniteOrderFixed.endomorphismFixedSubgroup_baseChange, ← Functor.mapIso_hom, hs,
    ← (hrep.baseChange (toAlgebraicClosure F)).2] at hb
  let U := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T
  obtain ⟨hmax, he⟩ := maximal_of_centralizer_le (T := U) ((bc).map j)
    (ht.baseChange (K := AlgebraicClosure F)) (hj.baseChange _) s (by
      intro A x hx
      apply hb A
      rw [mem_pointCentralizer] at hx
      rw [mem_endomorphismFixedSubgroup, comp_innerIso_hom, mul_inv_eq_iff_eq_mul]
      exact hx.symm)
  exact TransitionDensity.regular_of_centralizer hJ q s hs _ hmax he

variable [CharZero F] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ)

/-- Every auxiliary lift of a strong norm is regular. Only geometric
matching on the source is needed. -/
theorem regular_of_strong {q : rationalPoints J} (hq : N.Strong (E.project q)) :
    Nonempty (RegularModel φ q) := by
  obtain ⟨Z, i, hi, hc⟩ :=
    endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ (E.project q)).hom
  have hZ := N.target_torus hq hi
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { Z with comm := hZ.isCommMonObj }
  let P := E.centralQuotient.preimageTorus (T := T) i hZ hc
  refine regular_of_fixed_le (T := P) q (SubgroupPreimage.inclusion E.π i)
    (E.centralQuotient.preimage_isTorus (T := T) i hZ hc)
    (SubgroupPreimage.isClosedSubgroup _ _ hc) ?_ E.upstairs.isConnectedReductive E.innerUp
  rw [SubgroupPreimage.range_inclusion, hi.2]
  intro U x hx
  rw [mem_endomorphismFixedSubgroup] at hx
  rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, Category.assoc,
    ← Grp.comp_hom_hom, ← E.adjointAt_hom_comp_π, Grp.comp_hom_hom, ← Category.assoc, hx]

/-- Inclusion of the inverse image of the strong norm locus into the
regular locus of the auxiliary group. -/
def strongLift : {q : rationalPoints J // N.Strong (E.project q)} ↪ Regular φ where
  toFun q := ⟨q.val, E.regular_of_strong N q.property⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : Regular φ => x.val) h)

@[simp] theorem strongLift_val (q : {q : rationalPoints J // N.Strong (E.project q)}) :
    (E.strongLift N q).val = q.val := rfl

end Auxiliary

namespace LeviMatching.Forward
variable [TopologicalSpace F] [CharZero F]
  {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine H.X.left] [IsAffine K.X.left]
  [IsAffine J.X.left] [IsAffine V.X.left] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {σ : K ≅ K} {φ : J ≅ J} {ψ : V ≅ V}
  {L : LeviCoordinates α β} {N : NormData α θ} {n : NormData β σ}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {W : AuxiliaryLevi E B}

/-- On the regular auxiliary Levi, membership in the common rows can be
read from the embedded projection alone. -/
theorem commonRows_iff (h : Forward L W.down N n) (p : Regular ψ) :
    p ∈ W.commonRows N n ↔ N.Strong (W.down.chart.j (B.project p.val)) := by
  rw [← W.project]
  constructor
  · rintro ⟨_, _, ha⟩
    exact ha
  · intro ha
    refine ⟨?_, E.regular_of_strong N ha, ha⟩
    rw [W.project] at ha
    exact h.strong (twistedSemisimple_project B _ p.property.some.semisimple) ha

end LeviMatching.Forward

namespace LeviMatching
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {X M : SourceSpace F} {L : SourceLevi X M} {g : L.rationalNormalizer}
  {H K : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  [IsAffine H.X.left] [IsAffine K.X.left] {θ : H ≅ H} {σ : K ≅ K}
  {N : NormData X.α θ} {n : NormData M.α σ} {I : ChartIso σ σ}
variable {J V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left] [IsAffine V.X.left]
  {φ : J ≅ J} {ψ : V ≅ V} {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {W : AuxiliaryLevi E B}

/-- A normalizer preserves common rows in both directions, even when one
only specifies the relation between projected points. -/
theorem Forward.normalizer_common (h : Forward L.L W.down N n)
    (align : (L.normalizerIso g).Aligns I n n) {p q : Regular ψ}
    (hp : I.map (B.project p.val) = B.project q.val) :
    p ∈ W.commonRows N n ↔ q ∈ W.commonRows N n := by
  rw [h.commonRows_iff, h.commonRows_iff, ← hp]
  exact h.normalizer_strong align (twistedSemisimple_project B _ p.property.some.semisimple)

variable [LocallyOfFiniteType K.X.hom]
  {T : Stable B} {a : Factors n M.D T} {C : Transition T T}

local notation "perm" => ChartIso.mapEquiv (L.normalizerIso g)

/-- Construct the normalizer action from geometric alignment and the two
factor comparisons. Regularity of the ambient lifts follows from the norm. -/
theorem pairAction_of_aligned_normalizer (h : Forward L.L W.down N n)
    (align : (L.normalizerIso g).Aligns I n n)
    (ratio : ∀ x y, Moves I perm (n := n) (B := B) x y → ∀ r z, Moves I perm r z →
      a.relative.relative y z = C.weight x.val.1.val y.val.1.val *
        (C.weight r.val.1.val z.val.1.val)⁻¹ * a.relative.relative x r)
    (anchor : (∃ x y, Moves I perm (n := n) (B := B) x y) →
      ∃ x y, Moves I perm x y ∧ a.Δ y = C.weight x.val.1.val y.val.1.val *
        (X.D.ω g.val)⁻¹ * a.Δ x) :
    PairAction L.L W (N := N) (D := X.D) a C I g.val perm := by
  refine pairAction_of_normalizer h align ?_ ratio anchor
  intro p q hp hq
  exact ((h.normalizer_common align hp.1).mpr hq).2.choose

end LeviMatching
end Langlands.Endoscopy.SimultaneousTransfer
