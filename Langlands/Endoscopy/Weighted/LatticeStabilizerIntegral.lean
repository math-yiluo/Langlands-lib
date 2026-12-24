import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanProof
import Langlands.GroupScheme.IntegralModel.HyperspecialMaximalSplitTorus
import Langlands.GroupScheme.IntegralModel.ResidueSplitTorusGenericLift
import Langlands.GroupScheme.Rational.RelativeRootsCharacterSpan
import Langlands.Geometry.Building.IntegerValuation
import Langlands.GroupScheme.IntegralModel.CharacterValuationBound
import Langlands.Geometry.Building.KPSplitTorusBuildingProof
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity

/-! # Integral points of a hyperspecial model as a Lie lattice stabilizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RationalLie

open Langlands.GroupScheme

section Bound

variable {O F : Type*} [CommRing O] [Field F] [Algebra O F]
  {V : Type*} [AddCommGroup V] [Module F V] [Module O V] [IsScalarTower O F V]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}

/-- On a finitely generated `O`-submodule, an `F`-linear functional has bounded
valuation, when the valuation is at most one on `O`. -/
theorem exists_valuation_le_of_fg (hv : ∀ r : O, v (algebraMap O F r) ≤ 1)
    {Λ : Submodule O V} (hΛ : Λ.FG) (φ : V →ₗ[F] F) :
    ∃ B : Γ₀, ∀ y ∈ Λ, v (φ y) ≤ B := by
  classical
  obtain ⟨s, rfl⟩ := hΛ
  obtain ⟨B, hB⟩ := (s.image fun e => v (φ e)).exists_le
  refine ⟨B, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx => exact hB _ (Finset.mem_image_of_mem _ hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (v.map_add _ _).trans (max_le hx hy)
  | smul r x _ hx =>
    rw [← algebraMap_smul F r x, map_smul, smul_eq_mul, v.map_mul]
    calc v (algebraMap O F r) * v (φ x) ≤ 1 * B := mul_le_mul' (hv r) hx
      _ = B := one_mul B

/-- Eigenvalues of `F`-linear maps preserving a lattice on a fixed nonzero vector
have uniformly bounded valuation. -/
theorem exists_eigenvalue_bound (hv : ∀ r : O, v (algebraMap O F r) ≤ 1)
    {Λ : Submodule O V} (hΛ : Submodule.IsLattice F Λ) {X : V} (hX : X ≠ 0) :
    ∃ B : Γ₀, ∀ A : V →ₗ[F] V, (∀ y ∈ Λ, A y ∈ Λ) → ∀ c : F, A X = c • X → v c ≤ B := by
  obtain ⟨φ, hφ⟩ : ∃ φ : V →ₗ[F] F, φ X ≠ 0 := by
    by_contra h
    push Not at h
    exact hX ((Module.forall_dual_apply_eq_zero_iff F X).mp h)
  obtain ⟨B₀, hB₀⟩ := exists_valuation_le_of_fg hv hΛ.fg φ
  have key : ∀ x : V, ∃ C : Γ₀, ∀ A : V →ₗ[F] V, (∀ y ∈ Λ, A y ∈ Λ) →
      v (φ (A x)) ≤ C := by
    intro x
    have hx : x ∈ Submodule.span F (Λ : Set V) := by rw [hΛ.span_eq_top]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨B₀, fun A hA => hB₀ _ (hA y hy)⟩
    | zero => exact ⟨0, fun A _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨C, hC⟩ := hx
      obtain ⟨D, hD⟩ := hy
      exact ⟨max C D, fun A hA => by
        rw [map_add, map_add]
        exact (v.map_add _ _).trans (max_le_max (hC A hA) (hD A hA))⟩
    | smul c x _ hx =>
      obtain ⟨C, hC⟩ := hx
      exact ⟨v c * C, fun A hA => by
        rw [map_smul, map_smul, smul_eq_mul, v.map_mul]
        exact mul_le_mul' le_rfl (hC A hA)⟩
  obtain ⟨C, hC⟩ := key X
  refine ⟨C * (v (φ X))⁻¹, fun A hA c hc => ?_⟩
  have h := hC A hA
  rw [hc, map_smul, smul_eq_mul, v.map_mul] at h
  have hpos : v (φ X) ≠ 0 := (Valuation.ne_zero_iff v).mpr hφ
  calc v c = v c * v (φ X) * (v (φ X))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos, mul_one]
    _ ≤ C * (v (φ X))⁻¹ := mul_le_mul' h le_rfl

/-- In a multiplicatively archimedean value group, an element whose positive and
negative powers are all bounded is one. -/
theorem eq_one_of_pow_le_of_inv_pow_le [MulArchimedean Γ₀] {a B : Γ₀} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ^ n ≤ B) (h' : ∀ n : ℕ, a⁻¹ ^ n ≤ B) : a = 1 := by
  have key : ∀ b : Γ₀, (∀ n : ℕ, b ^ n ≤ B) → ¬ 1 < b := by
    intro b hb hlt
    obtain ⟨n, hn⟩ := MulArchimedean.arch B hlt
    have hpos : 0 < b ^ n := pow_pos (zero_lt_one.trans hlt) n
    have h1 : b ^ n * b ≤ b ^ n * 1 := by
      rw [mul_one, ← pow_succ]
      exact (hb (n + 1)).trans hn
    exact (not_le.mpr hlt) ((mul_le_mul_iff_right₀ hpos).mp h1)
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · exact absurd ((one_lt_inv₀ (zero_lt_iff.mpr ha)).mpr hlt) (key a⁻¹ h')
  · exact heq
  · exact absurd hgt (key a h)

end Bound

section Torus

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- The rational adjoint action commutes with scalars. -/
theorem smul_scalar_comm (g : rationalPoints G) (c : k) (x : Space G) :
    g • (c • x) = c • (g • x) :=
  map_smul (GroupScheme.adjoint G k (AffineWeil.sectionsCoeffEquiv k G g)) c x

theorem pow_smul_eq_of_smul_eq {g : rationalPoints G} {X : Space G} {c : k}
    (h : g • X = c • X) (n : ℕ) : g ^ n • X = c ^ n • X := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, h, smul_scalar_comm, ih, smul_smul, ← pow_succ']

theorem inv_smul_eq_of_smul_eq {g : rationalPoints G} {X : Space G} {c : k} (hc : c ≠ 0)
    (h : g • X = c • X) : g⁻¹ • X = c⁻¹ • X := by
  have h1 : X = c • (g⁻¹ • X) := by
    rw [← smul_scalar_comm, ← h, inv_smul_smul]
  calc g⁻¹ • X = c⁻¹ • (c • (g⁻¹ • X)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • X := by rw [← h1]

/-- The affine character value at the coefficient point of a rational point is
the rational character evaluation. -/
theorem characterValue_sectionsCoeffEquiv {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (α : characterLattice T) (s : rationalPoints T.toGrp) :
    (Lie.characterValue α (AffineWeil.sectionsCoeffEquiv k T.toGrp s) : k) =
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm α) s : k) := by
  rw [rationalCharacterEval_eq_affineUnitsEquiv]
  have hp : Langlands.AlgebraicGeometry.PointTopology.rationalPointEquiv k T.toGrp.X s =
      AffineWeil.sectionsCoeffEquiv k T.toGrp s := by
    apply Over.OverMorphism.ext
    rw [Langlands.AlgebraicGeometry.PointTopology.rationalPointEquiv_left,
      AffineWeil.sectionsCoeffEquiv_left]
  rw [hp]
  rfl

/-- A rational torus point acts on a weight vector by the value of the weight. -/
theorem smul_eq_of_mem_weightSpace {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) {α : characterLattice T} {X : Space G} (hX : X ∈ weightSpace i α)
    (s : rationalPoints T.toGrp) :
    rationalPoints.map i s • X =
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm α) s : k) •
        X := by
  have h := hX k (AffineWeil.sectionsCoeffEquiv k T.toGrp s)
  have hid : lieKernelMapLinear G (Algebra.ofId (CommRingCat.of k) k) X = X :=
    TorusConjugation.lieKernelMapLinear_ofId_self G X
  rw [hid] at h
  rw [← characterValue_sectionsCoeffEquiv, ← h]
  change GroupScheme.adjoint G k
    (AffineWeil.sectionsCoeffEquiv k G (rationalPoints.map i s)) X = _
  rw [AffineWeil.sectionsCoeffEquiv_target]

end Torus

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

theorem normalizedValuation_integer_le_one (r : ↥𝒪[F]) :
    FML.normalizedMultiplicativeValuation F (algebraMap ↥𝒪[F] F r) ≤ 1 :=
  (Geometry.Building.normalizedMultiplicativeValuation_le_one_iff _).2 ⟨r, rfl⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem pow_smul_mem_lattice_iff(M : IntegralModel ↥𝒪[F] F G) {g : rationalPoints G}
    (hg : ∀ x, g • x ∈ lattice M ↔ x ∈ lattice M) (n : ℕ) (x : Space G) :
    g ^ n • x ∈ lattice M ↔ x ∈ lattice M := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_smul, ih, hg]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem inv_smul_mem_lattice_iff(M : IntegralModel ↥𝒪[F] F G) {g : rationalPoints G}
    (hg : ∀ x, g • x ∈ lattice M ↔ x ∈ lattice M) (x : Space G) :
    g⁻¹ • x ∈ lattice M ↔ x ∈ lattice M := by
  rw [← hg, smul_inv_smul]

/-- A rational torus point whose adjoint action stabilizes the Lie lattice of a
smooth model takes unit values on the roots. -/
theorem valuation_rationalCharacterEval_eq_one (M : IntegralModel ↥𝒪[F] F G)
    (hS : M.IsSmooth) {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (s : rationalPoints T.toGrp)
    (hs : ∀ x, rationalPoints.map i s • x ∈ lattice M ↔ x ∈ lattice M)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    FML.normalizedMultiplicativeValuation F
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm α) s : F) =
        1 := by
  set v := FML.normalizedMultiplicativeValuation F
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  set u := rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm α) s
  set g := rationalPoints.map i s
  have hgX : g • (X : Space G) = (u : F) • X := smul_eq_of_mem_weightSpace i hX s
  have hginvX : g⁻¹ • (X : Space G) = (u : F)⁻¹ • X := inv_smul_eq_of_smul_eq u.ne_zero hgX
  let e := GenericLie.equiv ↥𝒪[F] G
  have hX0' : e.symm X ≠ 0 := by
    intro h
    apply hX0
    exact e.symm.injective (h.trans (map_zero _).symm)
  obtain ⟨B, hB⟩ := exists_eigenvalue_bound normalizedValuation_integer_le_one
    (IntegralModel.lieLattice_isLattice hS) hX0'
  let A : rationalPoints G → (GenericLie ↥𝒪[F] G →ₗ[F] GenericLie ↥𝒪[F] G) := fun h =>
    e.symm.toLinearMap ∘ₗ (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G h)) ∘ₗ
      e.toLinearMap
  have hA : ∀ h : rationalPoints G, (∀ x, h • x ∈ lattice M ↔ x ∈ lattice M) →
      ∀ y ∈ M.lieLattice, A h y ∈ M.lieLattice := by
    intro h hh y hy
    have hy' : e y ∈ lattice M := by
      show e.symm (e y) ∈ M.lieLattice
      rwa [LinearEquiv.symm_apply_apply]
    exact (hh (e y)).2 hy'
  have hAX : ∀ (h : rationalPoints G) (c : F), h • (X : Space G) = c • X →
      A h (e.symm X) = c • e.symm X := by
    intro h c hc
    change e.symm (h • e (e.symm X)) = _
    rw [LinearEquiv.apply_symm_apply, hc, map_smul]
  apply eq_one_of_pow_le_of_inv_pow_le (B := B) ((Valuation.ne_zero_iff v).mpr u.ne_zero)
  · intro n
    rw [← map_pow]
    exact hB (A (g ^ n)) (hA _ (pow_smul_mem_lattice_iff M hs n)) _
      (hAX _ _ (pow_smul_eq_of_smul_eq hgX n))
  · intro n
    rw [← map_inv₀, ← map_pow]
    exact hB (A (g⁻¹ ^ n))
      (hA _ (pow_smul_mem_lattice_iff M (inv_smul_mem_lattice_iff M hs) n)) _
      (hAX _ _ (pow_smul_eq_of_smul_eq hginvX n))

/-- A point of a maximal split torus with unit root values whose image has
unit character values has unit character values on the torus. -/
theorem mem_characterValuationKernel_of_relativeRoots (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (s : rationalPoints T.toGrp)
    (hroot : ∀ α ∈ relativeRoots i, FML.normalizedMultiplicativeValuation F
      (rationalCharacterEval ((rationalCharacters.equivCharacterLattice T).symm α) s : F) = 1)
    (hchar : rationalPoints.map i s ∈
      Geometry.Building.characterValuationKernel (FML.normalizedMultiplicativeValuation F) G) :
    s ∈ Geometry.Building.characterValuationKernel
      (FML.normalizedMultiplicativeValuation F) T.toGrp := by
  set v := FML.normalizedMultiplicativeValuation F
  rw [← Geometry.Building.IntegerValuation.rationalCharacterValuation_ker, MonoidHom.mem_ker]
  rw [← Geometry.Building.IntegerValuation.rationalCharacterValuation_ker,
    MonoidHom.mem_ker] at hchar
  set w := (Geometry.Building.IntegerValuation.rationalCharacterValuation v T.toGrp s).toAdd
    with hw
  let ψ : characterLattice T →ₗ[ℤ] ℚ :=
    ((Int.castAddHom ℚ).comp (w.comp
      (rationalCharacters.equivCharacterLattice T).symm.toAddMonoidHom)).toIntLinearMap
  have hψ : ∀ α, ψ α = (w ((rationalCharacters.equivCharacterLattice T).symm α) : ℚ) :=
    fun _ => rfl
  have hL : ψ.liftBaseChange ℚ = 0 := by
    apply LinearMap.ext_on (relativeRootsRestrictedCharactersSpan F G hG T i hi)
    rintro _ ⟨β, hβ, rfl⟩
    rw [LinearMap.zero_apply, LinearAlgebra.RationalSpan.toRat_apply,
      LinearMap.liftBaseChange_one_tmul, hψ, Int.cast_eq_zero]
    rcases hβ with hβ | ⟨χ, rfl⟩
    · rw [hw, Geometry.Building.IntegerValuation.rationalCharacterValuation_apply,
        (Geometry.Building.IntegerValuation.orderUnits_eq_one_iff v _).2 (hroot β hβ), toAdd_one]
    · have h : (Geometry.Building.IntegerValuation.rationalCharacterValuation v G
          (rationalPoints.map i s)).toAdd χ = 0 := by
        rw [hchar]
        rfl
      change (Geometry.Building.IntegerValuation.rationalCharacterValuation v T.toGrp s).toAdd
        (characterRestrict i χ) = 0
      rw [Geometry.Building.IntegerValuation.rationalCharacterValuation_characterRestrict]
      exact h
  have hw0 : w = 0 := by
    refine AddMonoidHom.ext fun χ => ?_
    have h := LinearMap.congr_fun hL
      (LinearAlgebra.RationalSpan.toRat (rationalCharacters.equivCharacterLattice T χ))
    rw [LinearMap.zero_apply, LinearAlgebra.RationalSpan.toRat_apply,
      LinearMap.liftBaseChange_one_tmul, hψ, AddEquiv.symm_apply_apply] at h
    exact_mod_cast h
  rw [← ofAdd_toAdd
    (Geometry.Building.IntegerValuation.rationalCharacterValuation v T.toGrp s), ← hw, hw0,
    ofAdd_zero]

omit [IsAffineHom G.X.hom] in
/-- Height zero means unit values of all rational characters. -/
theorem valuationHeight_eq_zero_iff (g : rationalPoints G) :
    valuationHeight G g = 0 ↔
      g ∈ Geometry.Building.characterValuationKernel
        (FML.normalizedMultiplicativeValuation F) G := by
  rw [← Geometry.Building.IntegerValuation.rationalCharacterValuation_ker, MonoidHom.mem_ker,
    Geometry.Building.IntegerValuation.rationalCharacterValuation_normalized, valuationHeight,
    neg_eq_zero]
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    refine AddMonoidHom.ext fun χ => ?_
    have := DFunLike.congr_fun h χ
    change ((Geometry.Building.IntegerValuation.rationalCharacterValuation
      (FML.normalizedMultiplicativeValuation F) G g).toAdd χ : ℝ) = 0 at this
    exact_mod_cast this
  · intro h
    rw [h, toAdd_one, AddMonoidHom.comp_zero]

/-- The integral points of a smooth model with connected reductive special fibre
are the height-zero rational points whose adjoint action stabilizes its Lie
lattice. -/
theorem mem_integralPoints_iff (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group))
    (hS : M.IsSmooth) (g : rationalPoints G) :
    g ∈ M.integralPoints ↔
      valuationHeight G g = 0 ∧ ∀ x : Space G, (g • x ∈ lattice M ↔ x ∈ lattice M) := by
  have hker : M.integralPoints ≤ Geometry.Building.characterValuationKernel
      (FML.normalizedMultiplicativeValuation F) G :=
    M.integralPoints_le_characterValuationKernel normalizedValuation_integer_le_one
  constructor
  · intro hg
    exact ⟨(valuationHeight_eq_zero_iff g).2 (hker hg), smul_mem_lattice M hg⟩
  · rintro ⟨hh, hl⟩
    obtain ⟨S, j, hSs, hj, hjk, hjF⟩ :=
      IntegralModel.exists_maximalSplitTorus_of_reductive_localField hG M hM
    obtain ⟨k₁, hk₁, k₂, hk₂, s, rfl⟩ :=
      BruhatTits.Cartan.hyperspecialModelTorusCartan F G hG M hM S hSs j hj hjk hjF g
    set t := rationalPoints.map (M.genericTorusMap S j) s with ht
    have htg : t = k₁⁻¹ * (k₁ * t * k₂) * k₂⁻¹ := by group
    have htchar : t ∈ Geometry.Building.characterValuationKernel
        (FML.normalizedMultiplicativeValuation F) G := by
      rw [htg]
      exact mul_mem (mul_mem (inv_mem (hker hk₁)) ((valuationHeight_eq_zero_iff _).1 hh))
        (inv_mem (hker hk₂))
    have htl : ∀ x, t • x ∈ lattice M ↔ x ∈ lattice M := by
      intro x
      rw [htg, mul_smul, mul_smul, smul_mem_lattice M (M.integralPoints.inv_mem hk₁), hl,
        smul_mem_lattice M (M.integralPoints.inv_mem hk₂)]
    have hs := mem_characterValuationKernel_of_relativeRoots hG _ hjF s
      (fun α hα => valuation_rationalCharacterEval_eq_one M hS _ s htl hα) htchar
    have hti : t ∈ M.integralPoints :=
      M.map_genericHom_mem_integralPoints_of_split_characterKernel
        Geometry.Building.normalizedMultiplicativeValuation_le_one_iff hSs j hj s hs
    exact M.integralPoints.mul_mem (M.integralPoints.mul_mem hk₁ hti) hk₂

end LocalField

end Langlands.Endoscopy.Weighted.RationalLie
