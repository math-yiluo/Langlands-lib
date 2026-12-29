import Langlands.Ngo.Hitchin.RotatingBranchCentre
import Langlands.Ngo.Hitchin.RotatingBranchSeparable
import Langlands.AlgebraicGeometry.AlgebraFunctorOpenCharts

/-! # Geometric embeddings of the branch as points of the cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.AlgebraFunctorOpenCharts

namespace Langlands.Ngo.Hitchin.Branch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {k F Ω : Type u} [Field k] [Field F] [Field Ω]
  [Algebra (LaurentSeries k) F] [Algebra (LaurentSeries k) Ω]
local notation "R" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "A" => integralClosure (PowerSeries k) F

abbrev geom (α : F →ₐ[K] Ω) := Spec.map (CommRingCat.ofHom α.toRingHom)

theorem geom_comp (α : F →ₐ[K] Ω) :
    geom α ≫ Spec.algebraMap K F = Spec.algebraMap K Ω :=
  spec_comp_strMap α

variable [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [FiniteDimensional (LaurentSeries k) F]

def toBranch (α : F →ₐ[K] Ω) := geom α ≫ Spec.algebraMap A F

theorem toBranch_comp (α : F →ₐ[K] Ω) :
    toBranch α ≫ Spec.algebraMap R A = Spec.algebraMap K Ω ≫ Spec.algebraMap R K := by
  rw [toBranch, Category.assoc, ← (generic_square (k := k) (F := F)).w,
    ← Category.assoc, geom_comp]

theorem exists_lift (a : Spec (.of Ω) ⟶ Spec (.of A))
    (ha : a ≫ Spec.algebraMap R A = Spec.algebraMap K Ω ≫ Spec.algebraMap R K) :
    ∃ α : F →ₐ[K] Ω, toBranch α = a := by
  have sq := generic_square (k := k) (F := F)
  let f := sq.lift _ _ ha.symm
  have hf : f ≫ Spec.algebraMap K F = Spec.algebraMap K Ω := sq.lift_fst _ _ _
  refine ⟨algHomOfSpec f hf, ?_⟩
  rw [toBranch, geom, spec_algHomOfSpec]
  exact sq.lift_snd _ _ _

variable {X Z : Scheme.{u}} {p : Z ⟶ X} {d : Spec (.of (PowerSeries k)) ⟶ X}
  (i : Spec (.of (integralClosure (PowerSeries k) F)) ⟶ pullback d p)
  (hi : i ≫ pullback.fst d p = Spec.algebraMap (PowerSeries k) (integralClosure (PowerSeries k) F))

abbrev point (α : F →ₐ[K] Ω) := toBranch α ≫ i ≫ pullback.snd d p

include hi in
theorem point_comp (α : F →ₐ[K] Ω) :
    point i α ≫ p = Spec.algebraMap K Ω ≫ Spec.algebraMap R K ≫ d := by
  rw [point, Category.assoc (toBranch α), Category.assoc i, ← pullback.condition, ← Category.assoc i, hi,
    ← Category.assoc, toBranch_comp, Category.assoc]

include hi in
theorem point_injective [Mono i] : Function.Injective (point (Ω := Ω) i) := by
  intro α β h
  have he : geom α = geom β := by
    apply (generic_square (k := k) (F := F)).hom_ext
    · rw [geom_comp, geom_comp]
    · change toBranch α = toBranch β
      apply (cancel_mono i).mp
      apply pullback.hom_ext
      · rw [Category.assoc (toBranch α), Category.assoc (toBranch β), hi, toBranch_comp, toBranch_comp]
      · simpa only [point, Category.assoc] using h
  exact AlgHom.ext fun x => congrArg (fun f => CommRingCat.Hom.hom f x) (Spec.map_injective he)

include hi in
theorem fixed_iff [IsAlgClosed k] [IsLocalRing (integralClosure (PowerSeries k) F)]
    [IsOpenImmersion i] [IsClosedImmersion i] (b : Z ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (g : Z ⟶ Z) [IsIso g] (hp : g ≫ p = p) (hb : g ≫ b = b)
    (α : F →ₐ[K] Ω) (y : Z) (hy : IsClosed {y})
    (hc : (i ≫ pullback.snd d p) (IsLocalRing.closedPoint A) = y) :
    g y = y ↔ ∃ β : F →ₐ[K] Ω, point i β = point i α ≫ g := by
  let j := pullback.lift (i ≫ pullback.fst d p) (i ≫ pullback.snd d p ≫ g)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hp, pullback.condition])
  have h₁ : j ≫ pullback.fst d p = i ≫ pullback.fst d p := pullback.lift_fst _ _ _
  have h₂ : j ≫ pullback.snd d p = i ≫ pullback.snd d p ≫ g := pullback.lift_snd _ _ _
  let z := IsLocalRing.closedPoint A
  have hz : ∀ w : Spec (.of A), w ⤳ z := fun w => IsLocalRing.specializes_closedPoint w
  subst y
  constructor
  · intro hf
    have hr := range_of_fix b i j g hb h₁ h₂ z hz hy hf
    let a := toBranch α ≫ IsOpenImmersion.lift i j hr
    have ha : a ≫ i = toBranch α ≫ j := by
      unfold a
      rw [Category.assoc, IsOpenImmersion.lift_fac]
    obtain ⟨β, hβ⟩ := exists_lift a (by
      rw [← hi, ← Category.assoc, ha, Category.assoc, h₁, hi, toBranch_comp])
    refine ⟨β, ?_⟩
    rw [point, point, hβ, ← Category.assoc, ha, Category.assoc, h₂]
    simp only [Category.assoc]
  · rintro ⟨β, hβ⟩
    have he : toBranch β ≫ i = toBranch α ≫ j := by
      apply pullback.hom_ext
      · rw [Category.assoc (toBranch β), Category.assoc (toBranch α), h₁, hi,
          toBranch_comp, toBranch_comp]
      · rw [Category.assoc (toBranch β), Category.assoc (toBranch α), h₂]
        simpa only [point, Category.assoc] using hβ
    let x := IsLocalRing.closedPoint Ω
    apply fix_of_meet i j (pullback.snd d p) g h₂ z hz hy (toBranch α x)
    exact ⟨toBranch β x, congrArg (fun f : Spec (.of Ω) ⟶ pullback d p => f x) he⟩

end Langlands.Ngo.Hitchin.Branch
