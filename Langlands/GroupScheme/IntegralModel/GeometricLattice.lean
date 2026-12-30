import Langlands.GroupScheme.IntegralModel.MaximalBoundedConstruction
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.Rational.MatrixEntryBoundedness
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # A smooth model containing a Galois-stable bounded subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Matrix

universe u

namespace Langlands.GroupScheme.IntegralModel.GeometricReduction

open GaloisPointComparison MatrixRepresentation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Lattice

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [ValuativeRel L]
  {G : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
  (ρ : MatrixRepresentation G (Fin n))

local notation "Gₗ" => baseChanged F L G
local notation "ρₗ" => ρ.baseChange (baseMap F L)
local notation "γ" => rationalConjugate F L G

omit [ValuativeRel L] in
private theorem matrix_action (σ : Gal(L/F)) (g : rationalPoints Gₗ) (v : Fin n → L) :
    σ ∘ (((ρₗ).rationalMatrix g : Matrix (Fin n) (Fin n) L) *ᵥ v) =
      ((ρₗ).rationalMatrix (γ σ g) : Matrix (Fin n) (Fin n) L) *ᵥ (σ ∘ v) := by
  rw [RealCompactForm.rationalMatrix_baseChange_conjugate]
  funext i
  exact RingHom.map_mulVec σ.toRingHom _ _ i

variable (B : Subgroup (rationalPoints (baseChanged F L G)))
  (hR : ∀ (σ : Gal(L/F)) (x : L), x ∈ 𝒪[L] → σ x ∈ 𝒪[L])
  (hB : ∀ (σ : Gal(L/F)) (g : rationalPoints (baseChanged F L G)),
    g ∈ B → rationalConjugate F L G σ g ∈ B)

include hR hB in
private theorem orbit_stable (σ : Gal(L/F)) (v : Fin n → L) (hv : v ∈ (ρₗ).orbitLattice B) :
    σ ∘ v ∈ (ρₗ).orbitLattice B := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨g, hg, j, rfl⟩
    rw [matrix_action]
    have he : σ ∘ (Pi.single j 1 : Fin n → L) = Pi.single j 1 := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [he]
    exact Submodule.subset_span ⟨_, hB σ g hg, j, rfl⟩
  | zero =>
    rw [show σ ∘ (0 : Fin n → L) = 0 by ext; simp]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y by ext; simp]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    let b : 𝒪[L] := ⟨σ a.val, hR σ _ a.property⟩
    rw [show σ ∘ (a • x) = b • (σ ∘ x) by ext; simp [Subring.smul_def, b]]
    exact Submodule.smul_mem _ b hx

private def preserves (g : rationalPoints Gₗ) : Prop :=
  ∀ v ∈ (ρₗ).orbitLattice B, ((ρₗ).rationalMatrix g : Matrix (Fin n) (Fin n) L) *ᵥ v ∈ (ρₗ).orbitLattice B

include hR hB in
private theorem preserves_conj (σ : Gal(L/F)) (g : rationalPoints Gₗ)
    (hg : preserves ρ B g) : preserves ρ B (γ σ g) := by
  intro v hv
  have he := orbit_stable ρ B hR hB σ _ (hg _ (orbit_stable ρ B hR hB σ.symm v hv))
  rw [matrix_action, show σ ∘ (σ.symm ∘ v) = v by ext; simp] at he
  exact he

variable [IsAffineHom (baseChanged F L G).X.hom] [Smooth (baseChanged F L G).X.hom]
  [IsDiscreteValuationRing 𝒪[L]] [HenselianLocalRing 𝒪[L]]
  [IsAlgClosed (IsLocalRing.ResidueField 𝒪[L])]

include hR hB in
private theorem model_of_entries (hρ : IsClosedSubgroup ρ)
    (he : (ρₗ).HasBoundedRationalEntries (B : Set (rationalPoints Gₗ))) :
    ∃ M : IntegralModel 𝒪[L] L Gₗ, M.IsSmooth ∧ B ≤ M.integralPoints ∧
      ∀ σ : Gal(L/F), ∀ g ∈ M.integralPoints, γ σ g ∈ M.integralPoints := by
  have hi : IsClosedSubgroup ρₗ := (hρ.baseChange _).comp_iso _
  have hb := (ρₗ).isAlgebraicallyBounded_of_entries hi B (fun _ hg => B.inv_mem hg) he
  let Λ := (ρₗ).orbitLattice B
  have hΛ := (ρₗ).isStableLatticeFor_orbitLattice B hb
  obtain ⟨U, -, hu⟩ := generalLinearLatticeIntegralModel 𝒪[L] L n Λ hΛ.1
  obtain ⟨C, f, hf⟩ := integralModelSchematicClosure 𝒪[L] L
    (GeneralLinear.groupScheme (Fin n) (CommRingCat.of L)) U Gₗ ρₗ hi
  obtain ⟨M, π, hπ⟩ := smoothening_exists 𝒪[L] L Gₗ inferInstance C
  have hiff (g : rationalPoints Gₗ) :
      g ∈ M.integralPoints ↔ preserves ρ B g ∧ preserves ρ B g⁻¹ := by
    rw [hπ.integralPoints_eq, hf.integralPoints_eq_comap, Subgroup.mem_comap, hu]
    have hmat : GeneralLinear.rationalPointsEquiv n (CommRingCat.of L)
        (rationalPoints.map ρₗ g) = (ρₗ).rationalMatrix g := by
      apply Units.ext
      rfl
    unfold GeneralLinear.StabilizesLattice preserves
    rw [hmat, map_inv, Matrix.coe_units_inv]
  refine ⟨M, hπ.1, fun g hg => (hiff g).mpr ⟨hΛ.2 g hg, hΛ.2 _ (B.inv_mem hg)⟩, ?_⟩
  intro σ g hg
  obtain ⟨hg₁, hg₂⟩ := (hiff g).mp hg
  rw [hiff, ← map_inv]
  exact ⟨preserves_conj ρ B hR hB σ _ hg₁, preserves_conj ρ B hR hB σ _ hg₂⟩

end Lattice

open Langlands.LocalGalois Langlands.LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

local notation "E" => inertiaFixedField F
local notation "H" => baseChanged F E G

local instance : ValuativeRel (inertiaFixedField F) :=
  ValuativeRel.ofValuation (fixedFieldValued F).v

/-- A subgroup of unramified points stable under coefficient automorphisms
and bounded in one faithful representation fits inside the unramified points
of a smooth integral model over the ground field. -/
theorem exists_smooth_model {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) (B : Subgroup (rationalPoints H))
    (hB : ∀ σ : Gal(E/F), ∀ g ∈ B, rationalConjugate F E G σ g ∈ B)
    (he : (ρ.baseChange (baseMap F E)).HasBoundedRationalEntries (B : Set (rationalPoints H))) :
    ∃ M : IntegralModel 𝒪[F] F G, M.IsSmooth ∧ B ≤ M.baseChangeUnramified.integralPoints := by
  let _ : IsAffineHom (H).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E))
    infer_instance
  let _ : Smooth (H).X.hom := by
    change Smooth (Limits.pullback.snd G.X.hom (baseMap F E))
    infer_instance
  have hr : (valuation E).valuationSubring = fixedFieldIntegers F :=
    fixedFieldIntrinsicIntegers_eq F
  have hR (σ : Gal(E/F)) (x : E) (hx : x ∈ 𝒪[E]) : σ x ∈ 𝒪[E] := by
    change x ∈ (valuation E).valuationSubring at hx
    change σ x ∈ (valuation E).valuationSubring
    rw [hr] at hx ⊢
    obtain ⟨y, hy⟩ := (unramifiedIntegerRange_conjugate_iff σ x).mpr ⟨⟨x, hx⟩, rfl⟩
    exact hy ▸ y.property
  have hrepr : ∃ M : IntegralModel (fixedFieldIntegers F) E H, M.IsSmooth ∧
      B ≤ M.integralPoints ∧ ∀ σ : Gal(E/F), ∀ g ∈ M.integralPoints,
        rationalConjugate F E G σ g ∈ M.integralPoints := by
    have hd : IsDiscreteValuationRing (fixedFieldIntegers F) :=
      (separableUnramifiedArithmetic F).2.2.2.1
    have hh : HenselianLocalRing (fixedFieldIntegers F) :=
      (separableUnramifiedArithmetic F).2.2.2.2
    have hc : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
      (fixedFieldResidueIsAlgClosure F).1
    rw [← hr] at hd hh hc ⊢
    exact model_of_entries ρ B hR hB hρ he
  obtain ⟨M, hm, hb, hs⟩ := hrepr
  obtain ⟨N, hn, ⟨e⟩⟩ := unramifiedSmoothModelDescent F G M hm hs
  exact ⟨N, hn, e.integralPoints_eq.symm ▸ hb⟩

end Langlands.GroupScheme.IntegralModel.GeometricReduction
