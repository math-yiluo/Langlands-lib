import Langlands.Stabilization.Geometric.UnramifiedClassProducts
import Langlands.Stabilization.Geometric.CentralProjection
import Langlands.GroupScheme.BaseChangeReflection

/-! # Coverage of the regular stable sums by products of ordinary classes -/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}

namespace GlobalCentralTorus

theorem RegularModTorus.stabilizer {x : G.Points V} (hx : Z.RegularModTorus x)
    (z : Z.Points V) (g : G.ComponentPoints V x.1)
    (he : Z.embedAt V x.1 z * x.2 = MulAut.conj g x.2) : z = 1 := by
  funext v
  let k := AtPlace F v.val
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hfpqc := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.1
  have : Flat (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap k (AlgebraicClosure k))
  have : Epi a := Over.epi_of_epi_left _
  apply (cancel_epi a).mp
  change a ≫ z v = a ≫ (1 : Z.LocalPoints v.val)
  rw [MonObj.comp_one]
  apply (hx v).2 (a ≫ z v)
  refine isConj_iff.mpr ⟨a ≫ g v,?_⟩
  have e : rationalPoints.map ((Z.localTorus v.val).embed (x.1 v)) (z v) * x.2 v =
      g v * x.2 v * (g v)⁻¹ := congrFun he v
  have e' := congrArg (a ≫ ·) e
  rw [rationalPoints.map_apply, MonObj.comp_mul, ← Category.assoc,
    MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv] at e'
  exact e'.symm

theorem RegularModTorus.exists_class {x : G.Points V} (hx : Z.RegularModTorus x)
    (hd : x.2 ∈ Z.domain V x.1) (ζ : Z.Character) :
    ∃ c : ζ.OrbitalClass V, x ∈ c.val := by
  let s : ζ.SS V := ⟨Z.orbit (Z.domain V) x.1 x.2,x.1,⟨x.2,hd⟩,rfl,
    fun v => (hx v).1.1,by
      rintro z ⟨g,hg⟩
      rw [hx.stabilizer z g.val hg,map_one]⟩
  exact ⟨⟨s.val,s,x.1,⟨x.2,hd⟩,⟨x.2,hd⟩,rfl,rfl,fun v =>
    ⟨(hx v).1.1,1,by intro n ρ; simp,Commute.one_right _,by rw [mul_one]⟩⟩,
    Z.mem_orbit _ _ _⟩

/-- Comparison of the local heights modulo central directions across
different global components inducing the same local indices. -/
structure HeightMaps (Z : GlobalCentralTorus G) (V : Finset (Place F)) where
  map : ∀ i j : G.Index, (RealCharacterDual F (G.component i).G ⧸ Z.centralDirections i) →ₗ[ℝ]
    (RealCharacterDual F (G.component j).G ⧸ Z.centralDirections j)
  local_eq : ∀ i j (x : G.ComponentPoints V (G.indices V i))
    (y : G.ComponentPoints V (G.indices V j)),
    (⟨_,x⟩ : G.Points V) = ⟨_,y⟩ → ∀ v : V,
      map i j (Z.quotientHeight i (G.localHeight i v.val (x v)).toAdd) =
        Z.quotientHeight j (G.localHeight j v.val (y v)).toAdd

namespace HeightMaps

def single (Z : GlobalCentralTorus G) (V : Finset (Place F)) [Subsingleton G.Index] :
    Z.HeightMaps V where
  map i j := by obtain rfl := Subsingleton.elim i j; exact LinearMap.id
  local_eq i j x y h v := by
    obtain rfl := Subsingleton.elim i j
    obtain rfl := eq_of_heq (Sigma.mk.inj h).2
    rfl

def central (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (ht : ∀ i, Z.heightImage i = ⊤) : Z.HeightMaps V where
  map _ _ := 0
  local_eq _ j _ _ _ _ := by
    symm
    apply (Z.quotientHeight_eq_zero j _).mpr
    rw [ht]
    trivial

theorem all_lifts (M : Z.HeightMaps V) (i : G.Index) (x : G.ComponentPoints V (G.indices V i))
    (hx : x ∈ Z.componentDomain V i) : Z.CentralAtAllLifts (V := V) ⟨_,x⟩ := by
  intro j y e
  rw [Z.mem_componentDomain_iff] at hx ⊢
  have he : M.map i j (Z.quotientHeight i (G.height V i x).toAdd) =
      Z.quotientHeight j (G.height V j y).toAdd := by
    change M.map i j (Z.quotientHeight i (∏ v : V, G.localHeight i v.val (x v)).toAdd) =
      Z.quotientHeight j (∏ v : V, G.localHeight j v.val (y v)).toAdd
    rw [toAdd_prod, toAdd_prod, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun v _ => M.local_eq i j x y e.symm v
  rw [← he,hx,map_zero]

variable [DecidableEq (Place F)]

theorem added (h : V ⊆ S) (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (M : Z.HeightMaps (S \ V)) {x : G.Points S} (hx : x.2 ∈ Z.domain S x.1)
    (ha : (G.restrictPoints h x).2 ∈ Z.domain V (G.restrictPoints h x).1) :
    Z.CentralAtAllLifts (G.restrictPoints (V := S \ V) Finset.sdiff_subset x) := by
  obtain ⟨j,x⟩ := x
  obtain ⟨i,hi⟩ := G.onto S j
  change G.indices S i = j at hi
  subst j
  let a : G.ComponentPoints V (G.indices V i) := fun v => x ⟨v.val,h v.property⟩
  let b : G.ComponentPoints (S \ V) (G.indices (S \ V) i) :=
    fun v => x ⟨v.val,Finset.sdiff_subset v.property⟩
  change a ∈ Z.domain V (G.indices V i) at ha
  change x ∈ Z.domain S (G.indices S i) at hx
  rw [Z.domain_indices hv] at ha
  rw [Z.domain_indices (fun w => h (hv w))] at hx
  change G.height S i x ∈ Z.heightImage i at hx
  rw [height_restrict h] at hx
  apply M.all_lifts i b
  change G.height (S \ V) i b ∈ Z.heightImage i
  exact ((Z.heightImage i).mul_mem_cancel_right (show G.height V i a ∈ Z.heightImage i
    from ha)).mp hx

end HeightMaps

end GlobalCentralTorus

namespace CoefficientCase.Enlargement

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} (Y : A.Enlargement S)

theorem covers_regular (M : A.Z.HeightMaps (S \ A.V))
    (δ : A.ζ.RegularStableClass S) (d : A.ζ.OrbitalClass S) (hd : d ∈ δ.orbits)
    (z : A.G.Points S) (hz : z ∈ d.val)
    (ha : (A.G.restrictPoints Y.P.subset z).2 ∈
      A.Z.domain A.V (A.G.restrictPoints Y.P.subset z).1) :
    ∃ (c : A.ζ.OrbitalClass A.V) (k : ↥(A.Z.semisimpleFactors (S \ A.V))),
      A.G.restrictPoints Y.P.subset z ∈ c.val ∧
        A.G.restrictPoints Finset.sdiff_subset z ∈ k.val := by
  have hr := δ.regular d hd z hz
  obtain ⟨c,hc⟩ := (hr.restrict Y.P.subset).exists_class ha A.ζ
  have hs : z.2 ∈ A.Z.domain S z.1 := by
    obtain ⟨_,j,x,_,he,_⟩ := d.property
    rw [he] at hz
    obtain ⟨t,b,rfl⟩ := hz
    exact (A.Z.domain S j).mul_mem (Y.T.center_mem j t)
      (show (b * x * b⁻¹).val ∈ A.Z.domain S j from (b * x * b⁻¹).property)
  let y := A.G.restrictPoints (V := S \ A.V) Finset.sdiff_subset z
  have hy : A.Z.RegularModTorus y := hr.restrict _
  exact ⟨c,⟨A.Z.fullOrbit y,y,rfl,M.added Y.P.subset A.T.arch hs ha,fun v => (hy v).1.1⟩,
    hc,A.Z.mem_orbit (fun _ => ⊤) y.1 y.2⟩

/-- The canonical regular product data from local height compatibility
and the integral factorization for unbounded semisimple factors. -/
def regularProducts (M : A.Z.HeightMaps (S \ A.V))
    (hu : ∀ (δ : A.ζ.RegularStableClass S) (k : ↥(A.Z.semisimpleFactors (S \ A.V))),
      k.val ∉ A.Z.unramifiedClasses A.V S → ∀ g, ∃ t : ℂ, ∀ c,
      Y.pairSemisimple (c,k) ∈ δ.orbits → ∀ f,
        Y.D.invariant (Y.D.orbital (Y.pairSemisimple (c,k))) (Y.P.tensor f g) =
          A.D.invariant (A.D.orbital c) f * t) : Y.RegularProducts where
  K := A.Z.semisimpleFactors (S \ A.V)
  classes := A.Z.semisimpleFactors_classes _
  pair := Y.pairSemisimple
  mem c k z hc hk := (Y.mem_pairSemisimple c k z).mpr ⟨hc,hk⟩
  covers := Y.covers_regular M
  unbounded := hu

end CoefficientCase.Enlargement

end Langlands.Stabilization.Geometric
