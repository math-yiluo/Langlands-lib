import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.Endoscopy.Weighted.DiagramActionsProof
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.DiagramCartanProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverProof

/-! # The rational Lie parameter of a centralizer diagram: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLieParameterProof

/-! ### Galois action on coefficients -/

section Galois

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The Galois automorphism on the coefficients of `K ⊗ M`. -/
def gal (σ : K ≃ₐ[F] K) (M : Type*) [AddCommGroup M] : K ⊗[ℤ] M →ₗ[ℤ] K ⊗[ℤ] M :=
  LinearMap.rTensor M σ.toAddEquiv.toAddMonoidHom.toIntLinearMap

theorem gal_tmul (σ : K ≃ₐ[F] K) {M : Type*} [AddCommGroup M] (r : K) (m : M) :
    gal σ M (r ⊗ₜ[ℤ] m) = σ r ⊗ₜ[ℤ] m := rfl

theorem baseChange_gal (σ : K ≃ₐ[F] K) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (v : K ⊗[ℤ] M) :
    f.baseChange K (gal σ M v) = gal σ N (f.baseChange K v) := by
  induction v using TensorProduct.inductionOn with
  | tmul r m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem equivBaseChange_gal (σ : K ≃ₐ[F] K) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M ≃ₗ[ℤ] N) (v : K ⊗[ℤ] M) :
    f.baseChange ℤ K M N (gal σ M v) = gal σ N (f.baseChange ℤ K M N v) :=
  baseChange_gal σ f.toLinearMap v

/-- Values of a scalar extension of a pairing point. -/
theorem diagramToralPoint_tmul (D : BasedDatum.{0,0,0}) (r : K) (y : D.Y) (χ : D.X) :
    diagramToralPoint D K (r ⊗ₜ[ℤ] y) χ = r * (D.datum.toLinearMap χ y : K) := by
  simp [diagramToralPoint, LinearMap.liftBaseChange_tmul]

/-- The change of a toral point by an automorphism of the datum and a Galois
automorphism of the values is the scalar extension of the inverse coweight map,
followed by the Galois action on coefficients. -/
theorem changePoint_diagramToralPoint (D : BasedDatum.{0,0,0}) (a : D.datum.Aut)
    (σ : K ≃ₐ[F] K) (x : K ⊗[ℤ] D.Y) :
    changePoint a.weightEquiv σ.toAddEquiv.toAddMonoidHom.toIntLinearMap
        (diagramToralPoint D K x) =
      diagramToralPoint D K (gal σ D.Y (a.coweightEquiv.symm.baseChange ℤ K D.Y D.Y x)) := by
  apply LinearMap.ext
  intro χ
  change σ (diagramToralPoint D K x (a.weightEquiv.symm χ)) = _
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    rw [LinearEquiv.baseChange_tmul, gal_tmul, diagramToralPoint_tmul, diagramToralPoint_tmul,
      map_mul, map_intCast]
    have h := a.toLinearMap_weightEquiv (a.weightEquiv.symm χ) (a.coweightEquiv.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    rw [h]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The same computation on the connected centre. -/
theorem changePoint_centralPoint (D : BasedDatum.{0,0,0}) (a : D.datum.Aut)
    (σ : K ≃ₐ[F] K) (y : DiagramCenter K D) :
    changePoint a.weightEquiv σ.toAddEquiv.toAddMonoidHom.toIntLinearMap
        (diagramToralPoint D K ((centralLattice D).subtype.baseChange K y)) =
      diagramToralPoint D K ((centralLattice D).subtype.baseChange K
        (gal σ _ ((diagramCenterAction D a).baseChange K y))) := by
  rw [changePoint_diagramToralPoint, baseChange_gal]
  congr 2
  induction y using TensorProduct.inductionOn with
  | tmul r m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Galois

/-! ### Weyl orbits and the change of a toral point -/

section Orbit

variable {D : BasedDatum.{0,0,0}} {K : Type} [Field K]

theorem changePoint_weylPoint (a w : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K) :
    changePoint a s (weylPoint w X) = weylPoint (a * w * a⁻¹) (changePoint a s X) := by
  apply LinearMap.ext
  intro χ
  change s (X (w.symm (a.symm χ))) = s (X (a.symm ((a * w * a⁻¹).symm χ)))
  congr 2
  change _ = a.symm (a (w.symm (a.symm χ)))
  rw [LinearEquiv.symm_apply_apply]

theorem conj_mem_leviWeyl (a : D.datum.Aut) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D Set.univ) :
    a.weightEquiv * w * a.weightEquiv⁻¹ ∈ leviWeyl D Set.univ := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, rfl⟩ := hx
    have h : a.weightEquiv * D.datum.reflection i * a.weightEquiv⁻¹ =
        D.datum.reflection (a.indexEquiv i) := by
      apply LinearEquiv.ext
      intro x
      have := a.weightEquiv_reflection i (a.weightEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
    rw [h]
    exact Subgroup.subset_closure ⟨_, Set.mem_univ _, rfl⟩
  | one =>
    rw [mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    have h : a.weightEquiv * (x * y) * a.weightEquiv⁻¹ =
        (a.weightEquiv * x * a.weightEquiv⁻¹) * (a.weightEquiv * y * a.weightEquiv⁻¹) := by
      group
    rw [h]
    exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have h : a.weightEquiv * x⁻¹ * a.weightEquiv⁻¹ =
        (a.weightEquiv * x * a.weightEquiv⁻¹)⁻¹ := by
      group
    rw [h]
    exact Subgroup.inv_mem _ hx

/-- The change of a toral point by an automorphism of the datum is compatible
with Weyl orbits. -/
theorem orbit_changePoint (a : D.datum.Aut) (s : K →ₗ[ℤ] K) {X X' : ToralPoint D K}
    (h : toralOrbit Set.univ X = toralOrbit Set.univ X') :
    toralOrbit Set.univ (changePoint a.weightEquiv s X) =
      toralOrbit Set.univ (changePoint a.weightEquiv s X') := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp h
  rw [changePoint_weylPoint]
  exact toralOrbit_eq_iff.mpr ⟨_, conj_mem_leviWeyl a hw, rfl⟩

end Orbit

section Fixed

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- A Weyl orbit is fixed as soon as one representative returns to it. -/
theorem isFixedToralClass_iff (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K) :
    IsFixedToralClass d X ↔ ∀ σ : K ≃ₐ[F] K,
      toralOrbit Set.univ (changePoint (pinningStar d σ).val.weightEquiv
        σ.toAddEquiv.toAddMonoidHom.toIntLinearMap X) = toralOrbit Set.univ X := by
  constructor
  · intro h σ
    exact h σ X rfl
  · intro h σ X' hX'
    exact (orbit_changePoint (pinningStar d σ).val
      σ.toAddEquiv.toAddMonoidHom.toIntLinearMap hX').trans (h σ)

omit [LocallyOfFiniteType G.X.hom] in
/-- The rational locus of a toral class depends only on its Weyl orbit. -/
theorem stableToralClass_eq_of_orbit (d : GaloisPinningData F K G)
    {X X' : ToralPoint (pinningDatum d) K}
    (ho : toralOrbit Set.univ X = toralOrbit Set.univ X') :
    stableToralClass d X = stableToralClass d X' :=
  Set.ext fun _ => ⟨fun hY => StableToralClassProof.mem_of_orbit_eq d hY ho,
    fun hY => StableToralClassProof.mem_of_orbit_eq d hY ho.symm⟩

end Fixed

/-! ### Uniqueness and Galois equivariance of the splitting -/

section Splitting

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  {K : Type} [Field K]

/-- The integral map from the second coordinates to the first torus, after scalar extension. -/
def secondToFirst :
    (K ⊗[ℤ] B.Y) × (DiagramCenter K H × DiagramCenter K G) →ₗ[K] K ⊗[ℤ] D'.Y :=
  (T.π.toIntLinearMap.baseChange K ∘ₗ C.g.baseChange K) ∘ₗ diagramSecondCoordinates K C

theorem secondToFirst_injective [CharZero K] :
    Function.Injective (secondToFirst (K := K) C) :=
  (DiagramCentersProof.pig_bijective K C).1.comp (DiagramCentersProof.second_bijective K C).1

theorem secondToFirst_splitting {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D') :
    secondToFirst C (s x, z y) = diagramFirstCoordinates K T (x, y) :=
  hs x y

/-- A splitting of the diagram is unique. -/
theorem splitting_unique [CharZero K] {s s' : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z z' : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (hs' : IsDiagramSplitting K C s' z') :
    s = s' ∧ z = z' := by
  have key : ∀ x y, (s x, z y) = (s' x, z' y) := fun x y =>
    secondToFirst_injective C
      ((secondToFirst_splitting C hs x y).trans (secondToFirst_splitting C hs' x y).symm)
  exact ⟨LinearEquiv.ext fun x => congrArg Prod.fst (key x 0),
    LinearEquiv.ext fun y => congrArg Prod.snd (key 0 y)⟩

variable {F : Type} [Field F] [Algebra F K]

theorem secondToFirst_gal (σ : K ≃ₐ[F] K) (u : K ⊗[ℤ] B.Y) (v : DiagramCenter K H)
    (w : DiagramCenter K G) :
    secondToFirst C (gal σ _ u, (gal σ _ v, gal σ _ w)) =
      gal σ _ (secondToFirst C (u, (v, w))) := by
  simp only [secondToFirst, LinearMap.comp_apply, diagramSecondCoordinates, diagramCentralSum,
    LinearMap.coprod_apply, baseChange_gal, map_add]

theorem firstCoordinates_gal (σ : K ≃ₐ[F] K) (x : K ⊗[ℤ] A.Y) (y : DiagramCenter K D') :
    diagramFirstCoordinates K T (gal σ _ x, gal σ _ y) =
      gal σ _ (diagramFirstCoordinates K T (x, y)) := by
  simp only [diagramFirstCoordinates, LinearMap.coprod_apply, baseChange_gal, map_add]

/-- The splitting commutes with the Galois action on coefficients. -/
theorem splitting_gal [CharZero K] {s : (K ⊗[ℤ] A.Y) ≃ₗ[K] K ⊗[ℤ] B.Y}
    {z : DiagramCenter K D' ≃ₗ[K] DiagramCenter K H × DiagramCenter K G}
    (hs : IsDiagramSplitting K C s z) (σ : K ≃ₐ[F] K) (x : K ⊗[ℤ] A.Y)
    (y : DiagramCenter K D') :
    s (gal σ _ x) = gal σ _ (s x) ∧ z (gal σ _ y) = (gal σ _ (z y).1, gal σ _ (z y).2) := by
  have key : (s (gal σ _ x), z (gal σ _ y)) =
      (gal σ _ (s x), (gal σ _ (z y).1, gal σ _ (z y).2)) := by
    apply secondToFirst_injective C
    rw [secondToFirst_splitting C hs, secondToFirst_gal, firstCoordinates_gal,
      ← secondToFirst_splitting C hs]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

end Splitting

/-! ### Coordinates and star actions of the diagram -/

section Diagram

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g : DiagramPinned F K} (L : DiagramLieData m a h b g)

theorem sourcePoint_eq (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum) :
    L.sourcePoint x y = diagramLiePoint a.pin m.pin L.T.e₁.toIntLinearMap x y := by
  simp only [DiagramLieData.sourcePoint, diagramLiePoint, diagramCentralVector,
    diagramFirstCoordinates, LinearMap.coprod_apply, map_add]

theorem barredPoint_eq (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) :
    L.barredPoint u v =
      diagramLiePoint b.pin h.pin (L.C.h.symm.toLinearMap.comp L.T.e₂.toIntLinearMap) u v := by
  simp only [DiagramLieData.barredPoint, diagramLiePoint, diagramCentralVector,
    diagramBarredCoordinates, LinearMap.coprod_apply, map_add]

theorem diagramLiePoint_zero {G A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom A.X.hom]
    (c : GaloisPinningData F K A) (d : GaloisPinningData F K G)
    (e : (pinningDatum c).Y →ₗ[ℤ] (pinningDatum d).Y) (y : DiagramCenter K (pinningDatum d)) :
    diagramLiePoint c d e 0 y = diagramCentralVector d y := by
  simp only [diagramLiePoint, map_zero, zero_add]

/-- The star action of a vertex, as automorphisms of its root datum. -/
def starHom (d : DiagramPinned F K) : (K ≃ₐ[F] K) →* d.datum.datum.Aut :=
  (basedAutomorphisms d.datum.datum d.datum.base).subtype.comp (pinningStar d.pin)

theorem starHom_simple (d : DiagramPinned F K) (σ : K ≃ₐ[F] K) :
    (starHom d σ).indexEquiv '' d.datum.simple = d.datum.simple := by
  have hσ : ∀ j, j ∈ d.datum.simple ↔ (starHom d σ).indexEquiv j ∈ d.datum.simple :=
    (pinningStar d.pin σ).2
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (hσ j).mp hj
  · intro hi
    refine ⟨(starHom d σ).indexEquiv.symm i, ?_, Equiv.apply_symm_apply _ _⟩
    rw [hσ, Equiv.apply_symm_apply]
    exact hi

end Diagram

/-! ### Assembly -/

section Assembly

variable (hC : DiagramCartanStatement) (hL : DiagramLieCoverStatement)
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
  [CharZero K] {m a h b g : DiagramPinned F K} (L : DiagramLieData m a h b g)

omit [CharZero K] in
include hL L in
/-- The orbit of a central vector of the first centralizer determines its coordinate. -/
theorem center_eq_of_orbit {y y' : DiagramCenter K m.datum}
    (ho : toralOrbit Set.univ (diagramCentralVector m.pin y) =
      toralOrbit Set.univ (diagramCentralVector m.pin y')) : y = y' := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  have := (hF.2.2 0 y).2.1 0 y'
  rw [diagramLiePoint_zero, diagramLiePoint_zero] at this
  exact (this.mp ho).2

omit [CharZero K] in
include hL in
/-- Every toral point of the first centralizer has source coordinates. -/
theorem source_surj (X : ToralPoint m.datum K) : ∃ x y, L.sourcePoint x y = X := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  obtain ⟨⟨x, y⟩, hxy⟩ := hF.2.1.2 X
  exact ⟨x, y, by rw [sourcePoint_eq]; exact hxy⟩

omit [CharZero K] in
include hL in
theorem source_regular_iff (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum) :
    ToralRegular (L.sourcePoint x y) ↔ ToralRegular (diagramToralPoint a.datum K x) := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  rw [sourcePoint_eq]
  exact (hF.2.2 x y).1

omit [CharZero K] in
include hL in
theorem source_orbit (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum)
    (x' : K ⊗[ℤ] a.datum.Y) (y' : DiagramCenter K m.datum) :
    toralOrbit Set.univ (L.sourcePoint x y) = toralOrbit Set.univ (L.sourcePoint x' y') ↔
      toralOrbit Set.univ (diagramToralPoint a.datum K x) =
        toralOrbit Set.univ (diagramToralPoint a.datum K x') ∧ y = y' := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  rw [sourcePoint_eq, sourcePoint_eq]
  exact (hF.2.2 x y).2.1 x' y'

omit [CharZero K] in
include hL in
theorem source_fixed_iff (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum) :
    IsFixedToralClass m.pin (L.sourcePoint x y) ↔
      IsFixedToralClass a.pin (diagramToralPoint a.datum K x) ∧
        IsFixedToralClass m.pin (diagramCentralVector m.pin y) := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  rw [sourcePoint_eq]
  exact (hF.2.2 x y).2.2.1

omit [CharZero K] in
include hL in
theorem source_class (x : K ⊗[ℤ] a.datum.Y) (y : DiagramCenter K m.datum) (Z : m.lie)
    (hZ : IsDiagramCentralLie m.pin y Z) :
    stableToralClass m.pin (L.sourcePoint x y) =
      (fun V => Lie.targetMapLinear L.firstMap F V + Z) ''
        stableToralClass a.pin (diagramToralPoint a.datum K x) := by
  have hF := (hL m.pin).2 a.pin L.firstMap _ _ L.firstCover L.first
  rw [sourcePoint_eq]
  exact (hF.2.2 x y).2.2.2 Z hZ

omit [CharZero K] in
include hL in
theorem barred_regular_iff (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) :
    ToralRegular (L.barredPoint u v) ↔ ToralRegular (diagramToralPoint b.datum K u) := by
  have hS := (hL h.pin).2 b.pin L.secondMap _ _ L.secondCover L.second
  rw [barredPoint_eq]
  exact (hS.2.2 u v).1

omit [CharZero K] in
include hL in
theorem barred_orbit {u u' : K ⊗[ℤ] b.datum.Y} (v : DiagramCenter K h.datum)
    (ho : toralOrbit Set.univ (diagramToralPoint b.datum K u) =
      toralOrbit Set.univ (diagramToralPoint b.datum K u')) :
    toralOrbit Set.univ (L.barredPoint u v) = toralOrbit Set.univ (L.barredPoint u' v) := by
  have hS := (hL h.pin).2 b.pin L.secondMap _ _ L.secondCover L.second
  rw [barredPoint_eq, barredPoint_eq]
  exact ((hS.2.2 u v).2.1 u' v).mpr ⟨ho, rfl⟩

omit [CharZero K] in
include hL in
theorem barred_class (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum) (Z : h.lie)
    (hZ : IsDiagramCentralLie h.pin v Z) :
    stableToralClass h.pin (L.barredPoint u v) =
      (fun V => Lie.targetMapLinear L.secondMap F V + Z) ''
        stableToralClass b.pin (diagramToralPoint b.datum K u) := by
  have hS := (hL h.pin).2 b.pin L.secondMap _ _ L.secondCover L.second
  rw [barredPoint_eq]
  exact (hS.2.2 u v).2.2.2 Z hZ

omit [CharZero F] [IsAlgClosure F K] in
include hC in
theorem cartan_regular {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) (x : K ⊗[ℤ] a.datum.Y) :
    ToralRegular (diagramToralPoint a.datum K x) ↔
      ToralRegular (diagramToralPoint b.datum K (s x)) := by
  obtain ⟨ψ, hψ, -⟩ := diagramIsogeny.{0} L.T L.P L.first L.second
  exact (hC L.T L.P L.C L.first L.second ψ hψ K s z hs).2.2.2.2.2.1 x

omit [CharZero F] [IsAlgClosure F K] in
include hC in
theorem cartan_orbit {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) (x x' : K ⊗[ℤ] a.datum.Y) :
    toralOrbit Set.univ (diagramToralPoint a.datum K x) =
        toralOrbit Set.univ (diagramToralPoint a.datum K x') ↔
      toralOrbit Set.univ (diagramToralPoint b.datum K (s x)) =
        toralOrbit Set.univ (diagramToralPoint b.datum K (s x')) := by
  obtain ⟨ψ, hψ, -⟩ := diagramIsogeny.{0} L.T L.P L.first L.second
  exact (hC L.T L.P L.C L.first L.second ψ hψ K s z hs).2.2.2.2.2.2 x x'

include hL in
/-- Invariance of the central toral orbit passes to both barred centres. -/
theorem central_fixed {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) {y : DiagramCenter K m.datum}
    (hy : IsFixedToralClass m.pin (diagramCentralVector m.pin y)) :
    IsFixedToralClass h.pin (diagramCentralVector h.pin (z y).1) ∧
      IsFixedToralClass g.pin (diagramCentralVector g.pin (z y).2) := by
  have hAct := (diagramActions.{0,0} L.T L.P L.C L.first L.second (K ≃ₐ[F] K) (starHom a)
    (starHom b) (starHom m) (starHom h) (starHom g) (starHom_simple a) (starHom_simple b)
    L.transport).2 K s z hs
  have hfix : ∀ σ : K ≃ₐ[F] K,
      gal σ _ ((diagramCenterAction m.datum (starHom m σ)).baseChange K y) = y := by
    intro σ
    have h1 := (isFixedToralClass_iff m.pin _).mp hy σ
    rw [diagramCentralVector, changePoint_centralPoint] at h1
    exact center_eq_of_orbit hL L h1
  have hz : ∀ σ : K ≃ₐ[F] K, z y =
      (gal σ _ ((diagramCenterAction h.datum (starHom h σ)).baseChange K (z y).1),
        gal σ _ ((diagramCenterAction g.datum (starHom g σ)).baseChange K (z y).2)) := by
    intro σ
    conv_lhs => rw [← hfix σ]
    rw [(splitting_gal L.C hs σ 0 _).2, (hAct σ).2]
  constructor
  · rw [isFixedToralClass_iff]
    intro σ
    have h1 : gal σ _ ((diagramCenterAction (pinningDatum h.pin) (pinningStar h.pin σ).val).baseChange
        K (z y).1) = (z y).1 := (congrArg Prod.fst (hz σ)).symm
    rw [diagramCentralVector, changePoint_centralPoint, h1]
  · rw [isFixedToralClass_iff]
    intro σ
    have h1 : gal σ _ ((diagramCenterAction (pinningDatum g.pin) (pinningStar g.pin σ).val).baseChange
        K (z y).2) = (z y).2 := (congrArg Prod.snd (hz σ)).symm
    rw [diagramCentralVector, changePoint_centralPoint, h1]

omit [CharZero F] [IsAlgClosure F K] in
include hC in
/-- Invariance of the covering toral orbit passes to the second cover. -/
theorem semisimple_fixed {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) {x : K ⊗[ℤ] a.datum.Y}
    (hx : IsFixedToralClass a.pin (diagramToralPoint a.datum K x)) :
    IsFixedToralClass b.pin (diagramToralPoint b.datum K (s x)) := by
  have hOrb := cartan_orbit hC L hs
  have hAct := (diagramActions.{0,0} L.T L.P L.C L.first L.second (K ≃ₐ[F] K) (starHom a)
    (starHom b) (starHom m) (starHom h) (starHom g) (starHom_simple a) (starHom_simple b)
    L.transport).2 K s z hs
  rw [isFixedToralClass_iff] at hx ⊢
  intro σ
  have h1 := hx σ
  rw [changePoint_diagramToralPoint] at h1 ⊢
  have h2 := (hOrb _ _).mp h1
  have h3 : s (LinearEquiv.baseChange ℤ K (pinningDatum a.pin).Y (pinningDatum a.pin).Y
      (RootPairing.Equiv.coweightEquiv ((pinningStar a.pin) σ).val).symm x) =
      LinearEquiv.baseChange ℤ K (pinningDatum b.pin).Y (pinningDatum b.pin).Y
        (RootPairing.Equiv.coweightEquiv ((pinningStar b.pin) σ).val).symm (s x) :=
    (hAct σ).1 x
  rw [(splitting_gal L.C hs σ _ 0).1, h3] at h2
  exact h2

include hC hL in
/-- Any parameter of `Y` is computed by every splitting and every choice of
source coordinates of a toral representative of `Y`. -/
theorem param_spec {X : ToralPoint m.datum K} {Y : m.lie} {q : Set h.lie × g.lie}
    (hq : L.IsParameter Y q) {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) {x : K ⊗[ℤ] a.datum.Y} {y : DiagramCenter K m.datum}
    (hxy : L.sourcePoint x y = X) (hY : Y ∈ stableToralClass m.pin X) :
    q.1 = stableToralClass h.pin (L.barredPoint (s x) (z y).1) ∧
      IsDiagramCentralLie g.pin (z y).2 q.2 := by
  obtain ⟨s', z', hs', x', y', -, hY', hq1, hq2⟩ := hq
  obtain ⟨rfl, rfl⟩ := splitting_unique L.C hs' hs
  subst hxy
  have ho := StableToralClassProof.orbit_eq_of_mem m.pin hY' hY
  obtain ⟨hA, rfl⟩ := (source_orbit hL L x' y' x y).mp ho
  refine ⟨?_, hq2⟩
  rw [hq1]
  exact stableToralClass_eq_of_orbit h.pin
    (barred_orbit hL L _ ((cartan_orbit hC L hs' x' x).mp hA))

include hC hL in
/-- The decomposition data of a parameter, for any isogeny, splitting and
source coordinates. -/
theorem realizes {X : ToralPoint m.datum K} (hX : ToralRegular X) {Y : m.lie}
    (hY : Y ∈ stableToralClass m.pin X) (hqs : IsQuasiSplit b.group) {q : Set h.lie × g.lie}
    (hq : L.IsParameter Y q) (ψ : Isogeny a.datum b.datum) (hψ : IsDiagramIsogeny L.P ψ)
    {s : (K ⊗[ℤ] a.datum.Y) ≃ₗ[K] K ⊗[ℤ] b.datum.Y}
    {z : DiagramCenter K m.datum ≃ₗ[K] DiagramCenter K h.datum × DiagramCenter K g.datum}
    (hs : IsDiagramSplitting K L.C s z) {x : K ⊗[ℤ] a.datum.Y} {y : DiagramCenter K m.datum}
    (hxy : L.sourcePoint x y = X) :
    L.Realizes ψ Y q x y (s x) (z y).1 (z y).2 := by
  obtain ⟨hq1, hq2⟩ := param_spec hC hL L hq hs hxy hY
  subst hxy
  have hCar := hC L.T L.P L.C L.first L.second ψ hψ K s z hs
  have hBreg := (cartan_regular hC L hs x).mp ((source_regular_iff hL L x y).mp hX)
  obtain ⟨hAfix, hcfix⟩ :=
    (source_fixed_iff hL L x y).mp (StableToralClassProof.fixed_of_mem m.pin hY)
  have hBfix := semisimple_fixed hC L hs hAfix
  have hcfix' := central_fixed hL L hs hcfix
  obtain ⟨YZ, hYZ, -⟩ := ((hL m.pin).1 y).mp hcfix
  obtain ⟨YbarZ, hYbarZ, -⟩ := ((hL h.pin).1 (z y).1).mp hcfix'.1
  obtain ⟨YbarSc, hYbarSc⟩ := (stableToralClassRational b.pin _ hBreg).2.1 hqs hBfix
  rw [source_class hL L x y YZ hYZ] at hY
  obtain ⟨Ysc, hYsc, rfl⟩ := hY
  refine ⟨(barred_regular_iff hL L _ _).mpr hBreg, hq1, hq2, Ysc, YZ, YbarSc, YbarZ, rfl, hYZ,
    hYbarZ, hYsc, hYbarSc, ⟨hCar.2.2.1, hCar.2.2.2.1 hCar.2.2.1 x⟩, ?_⟩
  rw [hq1, barred_class hL L _ _ YbarZ hYbarZ]
  exact ⟨YbarSc, hYbarSc, rfl⟩

end Assembly

/-- The rational Lie parameter, from the Cartan comparison and the Lie cover
statements. -/
theorem diagramLieParameter_of (hC : DiagramCartanStatement) (hL : DiagramLieCoverStatement) :
    DiagramLieParameterStatement := by
  intro F K _ _ _ _ _ m a h b g L hqs
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨ψ, hψ, -⟩ := diagramIsogeny.{0} L.T L.P L.first L.second
  obtain ⟨⟨s, z⟩, ⟨hs, -⟩, -⟩ := (diagramCenters.{0} L.T L.P L.C L.first L.second K).2.2
  refine ⟨⟨ψ, hψ⟩, ⟨s, z, hs⟩, fun X hX Y hY => ?_⟩
  obtain ⟨x, y, rfl⟩ := source_surj hL L X
  obtain ⟨-, hcfix⟩ :=
    (source_fixed_iff hL L x y).mp (StableToralClassProof.fixed_of_mem m.pin hY)
  obtain ⟨Z, hZ, hZu⟩ := ((hL g.pin).1 (z y).2).mp (central_fixed hL L hs hcfix).2
  have hpar : L.IsParameter Y (stableToralClass h.pin (L.barredPoint (s x) (z y).1), Z) :=
    ⟨s, z, hs, x, y, hX, hY, rfl, hZ⟩
  refine ⟨⟨_, hpar, fun q hq => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨hq1, hq2⟩ := param_spec hC hL L hq hs rfl hY
    exact Prod.ext hq1 (hZu _ hq2)
  · obtain ⟨hq1, hq2⟩ := param_spec hC hL L hq hs rfl hY
    refine ⟨?_, fun Y' hY' => ?_, ⟨x, y, rfl⟩,
      fun ψ' hψ' s' z' hs' x' y' hxy' => realizes hC hL L hX hY hqs hq ψ' hψ' hs' hxy'⟩
    · obtain ⟨-, -, -, _, _, _, _, -, -, -, -, -, -, hmem⟩ :=
        realizes hC hL L hX hY hqs hq ψ hψ hs rfl
      exact ⟨_, hmem⟩
    · exact ⟨s, z, hs, x, y, hX,
        (((stableToralClassRational m.pin _ hX).2.2 Y hY).1 Y').mpr hY', hq1, hq2⟩

end DiagramLieParameterProof

/-- The rational Lie parameter of a centralizer diagram. -/
theorem diagramLieParameter : DiagramLieParameterStatement :=
  DiagramLieParameterProof.diagramLieParameter_of diagramCartan diagramLieCover

end Langlands.Endoscopy.Weighted
