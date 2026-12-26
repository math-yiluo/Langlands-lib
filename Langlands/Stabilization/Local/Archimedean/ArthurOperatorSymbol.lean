import Langlands.Stabilization.Local.Archimedean.ArthurOperatorTorus

/-! # The symbol of Arthur's operator along the twisted torus

For a regular twist `σ` the Harish-Chandra map `Γ_σ` is bijective, so a central `z` has a unique
preimage `Γ_σ⁻¹(z)`; the symbol of `δ^G_M(γ, z)` is the image of this preimage under the linear map
`Y ⊗ B ↦ c^G_M(Y) B`. This file shows that the preimages along the twisted torus have uniformly
finite support, that the symbol is invariant under `X ↦ X + W - σ₀ W`, and constructs a basis of
the symmetric tensors normalized as in MW IX.1.5. -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra TensorProduct Langlands.GMFamily

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

attribute [local instance 100] LieRing.ofAssociativeRing

universe v u

section Coordinates

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- A linear map evaluated through the coordinates of a basis, over a set containing the support. -/
theorem apply_eq_sum_repr {ι : Type*} (b : Module.Basis ι ℂ M) (g : M →ₗ[ℂ] N) {P : Finset ι}
    {t : M} (ht : (b.repr t).support ⊆ P) : g t = ∑ p ∈ P, b.repr t p • g (b p) := by
  conv_lhs => rw [← b.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.sum_of_support_subset _ ht _ (fun i _ => by rw [zero_smul, map_zero])]
  exact Finset.sum_congr rfl fun p _ => map_smul g _ _

/-- The coordinates of `g t` are supported in the union of the supports of the `g(b p)`. -/
theorem support_repr_map_subset {ι κ : Type*} [DecidableEq κ] (b : Module.Basis ι ℂ M)
    (b' : Module.Basis κ ℂ N) (g : M →ₗ[ℂ] N) {P : Finset ι} {t : M}
    (ht : (b.repr t).support ⊆ P) :
    (b'.repr (g t)).support ⊆ P.biUnion fun p => (b'.repr (g (b p))).support := by
  rw [apply_eq_sum_repr b g ht, map_sum]
  refine Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun p _ => ?_)
  rw [map_smul]
  exact Finsupp.support_smul

end Coordinates

section Preimage

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

variable (H) in
/-- A preimage of `V` under `Γ_σ`; the preimage when `Γ_σ` is bijective. -/
def hcPreimage (σ : L →ₗ[ℂ] L) (V : U) :
    symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H :=
  Function.invFun (symmetricHarishChandraMap H σ) V

theorem symmetricHarishChandraMap_hcPreimage (hC : IsSplitCartan H) {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) (V : U) :
    symmetricHarishChandraMap H σ.toLieHom.toLinearMap
      (hcPreimage H σ.toLieHom.toLinearMap V) = V :=
  Function.invFun_eq ((harishChandraMap_isomorphism L H hC σ hσ).2.2.2 V)

theorem hcPreimage_eq (hC : IsSplitCartan H) {σ : L ≃ₗ⁅ℂ⁆ L} (hσ : IsRegularTwist H σ) {V : U}
    {t : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H}
    (ht : symmetricHarishChandraMap H σ.toLieHom.toLinearMap t = V) :
    hcPreimage H σ.toLieHom.toLinearMap V = t :=
  (harishChandraMap_isomorphism L H hC σ hσ).2.2.1
    ((symmetricHarishChandraMap_hcPreimage hC hσ V).trans ht.symm)

/-- The coordinates of `Γ_σ⁻¹(V)` form a Harish-Chandra expansion of `V`. -/
theorem isHarishChandraExpansion_repr_hcPreimage (hC : IsSplitCartan H) {σ : L ≃ₗ⁅ℂ⁆ L}
    (hσ : IsRegularTwist H σ) {ιY ιB : Type u}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (V : U) :
    IsHarishChandraExpansion H σ.toLieHom.toLinearMap Y B V
      ((Y.tensorProduct B).repr (hcPreimage H σ.toLieHom.toLinearMap V)) := by
  unfold IsHarishChandraExpansion
  have hfun : (fun p : ιY × ιB =>
      symmetricHarishChandraMap H σ.toLieHom.toLinearMap (Y p.1 ⊗ₜ B p.2)) =
      ⇑(symmetricHarishChandraMap H σ.toLieHom.toLinearMap) ∘ ⇑(Y.tensorProduct B) := by
    funext p
    simp [Module.Basis.tensorProduct_apply']
  rw [hfun, ← Finsupp.apply_linearCombination, Module.Basis.linearCombination_repr,
    symmetricHarishChandraMap_hcPreimage hC hσ]

/-- The preimages `Γ_σ⁻¹(V)`, `σ` regular, lie in a fixed finite-dimensional subspace: their
coordinates in any basis are supported in a fixed finite set. -/
theorem exists_finset_support_hcPreimage (hC : IsSplitCartan H) (V : U) {ι : Type*}
    (b : Module.Basis ι ℂ (symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H)) :
    ∃ P : Finset ι, ∀ σ : L ≃ₗ⁅ℂ⁆ L, IsRegularTwist H σ →
      (b.repr (hcPreimage H σ.toLieHom.toLinearMap V)).support ⊆ P := by
  classical
  obtain ⟨u, hu, huV⟩ := exists_polyFamily_preimage H (rootSubmodule H)
    (span_rootSubmodule_union_eq_top hC) V
  obtain ⟨N, p, m, -, hpm⟩ :=
    Langlands.Algebra.exists_sum_of_mem_polyFamilies (transportFamily_mem_polyFamilies H _ hu)
  refine ⟨Finset.univ.biUnion fun i => (b.repr (m i)).support, fun σ hσ => ?_⟩
  obtain ⟨hq, hdet, -⟩ := harishChandraMap_isomorphism L H hC σ hσ
  have hs := (symmetricHarishChandraMap_transportFamily H σ.toLieHom.toLinearMap u
    (ArthurCasimir.twistInverse σ.toLieHom.toLinearMap hq hdet)
    (ArthurCasimir.twistInverse_spec σ.toLieHom.toLinearMap hq hdet)).trans (huV _)
  rw [hcPreimage_eq hC hσ hs, hpm, map_sum]
  refine Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun i _ => ?_)
  rw [map_smul]
  exact Finsupp.support_smul

end Preimage

section Symbol

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : RealLeviDatum L H E) (hC : IsSplitCartan H) (ν : D.A →ₗ[ℂ] ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- `y ↦ c^G_M(y)` on the symmetric tensors of `𝔮`. -/
def symbolForm : symmetricTensors (rootSubmodule H) →ₗ[ℂ] ℂ :=
  ArthurCasimir.arthurConstantLinear D arthurDecomposition hC ν ∘ₗ
    (rootTensorEnveloping H).toLinearMap ∘ₗ (symmetricTensors (rootSubmodule H)).subtype

/-- The symbol map `Y ⊗ B ↦ c^G_M(Y) B`. -/
def symbolMap :
    (symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H) →ₗ[ℂ] SymmetricAlgebra ℂ H :=
  TensorProduct.lift (LinearMap.lsmul ℂ (SymmetricAlgebra ℂ H) ∘ₗ symbolForm D hC ν)

theorem symbolMap_tmul (y : symmetricTensors (rootSubmodule H)) (b : SymmetricAlgebra ℂ H) :
    symbolMap D hC ν (y ⊗ₜ b) =
      D.arthurConstant ν (rootTensorEnveloping H (y : TensorAlgebra ℂ (rootSubmodule H))) • b := by
  rw [symbolMap, TensorProduct.lift.tmul]
  rfl

/-- Arthur's symbol of a combination `a` of the `Y_k ⊗ B_l` is the symbol map of the combination. -/
theorem arthurSymbol_eq_symbolMap {ιY ιB : Type u}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (a : ιY × ιB →₀ ℂ) :
    D.arthurSymbol ν Y B a =
      symbolMap D hC ν (Finsupp.linearCombination ℂ (Y.tensorProduct B) a) := by
  rw [Finsupp.linearCombination_apply, map_finsuppSum, RealLeviDatum.arthurSymbol]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [map_smul, Module.Basis.tensorProduct_apply', symbolMap_tmul, smul_smul]

/-- At a regular twist, Arthur's symbol of an expansion of `V` is the symbol map of `Γ_σ⁻¹(V)`. -/
theorem arthurSymbol_eq_hcPreimage {σ : L ≃ₗ⁅ℂ⁆ L} (hσ : IsRegularTwist H σ) {ιY ιB : Type u}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) {V : U} {a : ιY × ιB →₀ ℂ}
    (ha : IsHarishChandraExpansion H σ.toLieHom.toLinearMap Y B V a) :
    D.arthurSymbol ν Y B a = symbolMap D hC ν (hcPreimage H σ.toLieHom.toLinearMap V) := by
  rw [arthurSymbol_eq_symbolMap D hC ν Y B a,
    eq_repr_of_isHarishChandraExpansion σ.toLieHom.toLinearMap
      (harishChandraMap_isomorphism L H hC σ hσ).2.2.1 Y B
      (symmetricHarishChandraMap_hcPreimage hC hσ V) ha,
    Module.Basis.linearCombination_repr]

variable (σ₀ : L ≃ₗ⁅ℂ⁆ L) (hσ₀ : ∀ h : L, h ∈ H → σ₀ h ∈ H)
  (τ : H → L ≃ₗ⁅ℂ⁆ L) (hτ : ∀ X : H, IsWeightExponential H X (τ X))

include hτ in
/-- The symbol map is unchanged by the transport `Tens(τ(W)|_𝔮) ⊗ 1`. -/
theorem symbolMap_map_torusRoot (W : H)
    (t : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H) :
    symbolMap D hC ν (TensorProduct.map (symTensMap (rootSubmodule H) (torusRoot τ hτ W))
      LinearMap.id t) = symbolMap D hC ν t := by
  have key : symbolMap D hC ν ∘ₗ TensorProduct.map
      (symTensMap (rootSubmodule H) (torusRoot τ hτ W)) LinearMap.id = symbolMap D hC ν := by
    apply TensorProduct.ext'
    intro y b
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, symbolMap_tmul,
      symbolMap_tmul, coe_symTensMap,
      rootTensorEnveloping_tensMap H (τ W).toLieHom (torusRoot τ hτ W) (torusRoot_apply τ hτ W),
      arthurConstant_torus τ hτ hC D arthurDecomposition ν W]
  exact LinearMap.congr_fun key t

include hσ₀ hτ in
/-- The symbol of a central `z` at `σ_X` is invariant under `X ↦ X + W - σ₀ W`. -/
theorem symbolMap_hcPreimage_torus {z : U} (hz : z ∈ Subalgebra.center ℂ U) {X : H}
    (hX : IsRegularTwist H (σ₀.trans (τ X))) (W : H) :
    symbolMap D hC ν (hcPreimage H (torusTwist σ₀ τ (X + W - cartanTwist σ₀ hσ₀ W)) z) =
      symbolMap D hC ν (hcPreimage H (torusTwist σ₀ τ X) z) := by
  set t := hcPreimage H (torusTwist σ₀ τ X) z with ht_def
  have ht : symmetricHarishChandraMap H (torusTwist σ₀ τ X) t = z :=
    symmetricHarishChandraMap_hcPreimage hC hX z
  have hconj := symmetricHarishChandraMap_conj H (torusTwist σ₀ τ X)
    (torusTwist σ₀ τ (X + W - cartanTwist σ₀ hσ₀ W)) (τ W).toLieHom
    (torus_comp_twist σ₀ hσ₀ τ hτ hC X W) (fun h hh => torus_apply_cartan τ hτ hC W hh)
    (torusRoot τ hτ W) (torusRoot_apply τ hτ W) t
  rw [ht, envelopingMap_eq_self_of_commute hC W (τ W) (hτ W)
    (Subalgebra.mem_center_iff.mp hz _)] at hconj
  have h1 : hcPreimage H (torusTwist σ₀ τ (X + W - cartanTwist σ₀ hσ₀ W)) z =
      TensorProduct.map (symTensMap (rootSubmodule H) (torusRoot τ hτ W)) LinearMap.id t :=
    hcPreimage_eq hC (isRegularTwist_conj σ₀ hσ₀ τ hτ hC hX W) hconj
  rw [h1, symbolMap_map_torusRoot D hC ν τ hτ W t]

/-- `s_l(X)`: the coordinate `l` of the symbol of `z` at `σ_X`. -/
def symbolCoeff (z : UniversalEnvelopingAlgebra ℂ L) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (l : ιB) (X : H) : ℂ :=
  B.repr (symbolMap D hC ν (hcPreimage H (torusTwist σ₀ τ X) z)) l

/-- The symbols of `z` along the regular twisted torus are combinations of finitely many `B_l`. -/
theorem exists_finset_symbolCoeff (z : UniversalEnvelopingAlgebra ℂ L) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) :
    ∃ T : Finset ιB, ∀ X : H, IsRegularTwist H (σ₀.trans (τ X)) →
      symbolMap D hC ν (hcPreimage H (torusTwist σ₀ τ X) z) =
        ∑ l ∈ T, symbolCoeff D hC ν σ₀ τ z B l X • B l := by
  classical
  set b := Module.Basis.ofVectorSpace ℂ
    (symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H)
  obtain ⟨P, hP⟩ := exists_finset_support_hcPreimage hC z b
  refine ⟨P.biUnion fun p => (B.repr (symbolMap D hC ν (b p))).support, fun X hX => ?_⟩
  have hsupp := support_repr_map_subset b B (symbolMap D hC ν) (hP _ hX)
  exact apply_eq_sum_repr B LinearMap.id hsupp

/-- `s_l(X)` through the coordinates of `Γ_{σ_X}⁻¹(z)` in a basis `Y ⊗ B'`, over a set containing
their support. -/
theorem symbolCoeff_eq_sum (z : UniversalEnvelopingAlgebra ℂ L) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) {ιY ιB' : Type*}
    (Y : Module.Basis ιY ℂ (symmetricTensors (rootSubmodule H)))
    (B' : Module.Basis ιB' ℂ (SymmetricAlgebra ℂ H)) (l : ιB) (X : H) {P : Finset (ιY × ιB')}
    (hP : ((Y.tensorProduct B').repr (hcPreimage H (torusTwist σ₀ τ X) z)).support ⊆ P) :
    symbolCoeff D hC ν σ₀ τ z B l X =
      ∑ p ∈ P, (Y.tensorProduct B').repr (hcPreimage H (torusTwist σ₀ τ X) z) p *
        B.repr (symbolMap D hC ν (Y p.1 ⊗ₜ B' p.2)) l := by
  have := apply_eq_sum_repr (Y.tensorProduct B')
    ((Finsupp.lapply l) ∘ₗ B.repr.toLinearMap ∘ₗ symbolMap D hC ν) hP
  simpa [symbolCoeff, Module.Basis.tensorProduct_apply'] using this

end Symbol

section UnitBasis

variable (M : Type v) [AddCommGroup M] [Module ℂ M]

/-- The tensor `1` as a symmetric tensor. -/
def symmetricOne : symmetricTensors M :=
  ⟨1, ArthurCasimir.one_mem_symmetricTensors (M := M)⟩

/-- The constant term of a symmetric tensor. -/
def constantTerm : symmetricTensors M →ₗ[ℂ] ℂ :=
  TensorAlgebra.algebraMapInv.toLinearMap ∘ₗ (symmetricTensors M).subtype

theorem constantTerm_one : constantTerm M (symmetricOne M) = 1 :=
  map_one (TensorAlgebra.algebraMapInv (R := ℂ) (M := M))

/-- The splitting `t ↦ (ε(t), t - ε(t) 1)` of the symmetric tensors as `ℂ × ker ε`. -/
def unitSplitting : symmetricTensors M ≃ₗ[ℂ] ℂ × LinearMap.ker (constantTerm M) where
  toFun t := (constantTerm M t, ⟨t - constantTerm M t • symmetricOne M, by
    simp [LinearMap.mem_ker, constantTerm_one]⟩)
  map_add' s t := by
    refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
    simp [add_smul]
    try abel
  map_smul' c t := by
    refine Prod.ext (map_smul _ _ _) (Subtype.ext ?_)
    simp [smul_sub, mul_smul]
  invFun p := p.1 • symmetricOne M + p.2
  left_inv t := by simp
  right_inv p := by
    have hp := LinearMap.mem_ker.mp p.2.2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [constantTerm_one, hp]
    · simp [constantTerm_one, hp]

/-- A basis `Y` of the symmetric tensors with `Y_{k₀} = 1` and every other vector of constant
term zero (MW IX.1.5). -/
def unitBasis :
    Module.Basis (Unit ⊕ Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker (constantTerm M))) ℂ
      (symmetricTensors M) :=
  ((Module.Basis.singleton Unit ℂ).prod
    (Module.Basis.ofVectorSpace ℂ (LinearMap.ker (constantTerm M)))).map (unitSplitting M).symm

theorem isUnitNormalized_unitBasis : IsUnitNormalized (unitBasis M) (Sum.inl ()) := by
  constructor
  · simp [unitBasis, unitSplitting, symmetricOne]
  · rintro (⟨⟩ | i) hk
    · exact absurd rfl hk
    · have h := (Module.Basis.ofVectorSpace ℂ (LinearMap.ker (constantTerm M)) i).2
      rw [LinearMap.mem_ker] at h
      have hY : unitBasis M (Sum.inr i) =
          (Module.Basis.ofVectorSpace ℂ (LinearMap.ker (constantTerm M)) i :
            symmetricTensors M) := by
        simp [unitBasis, unitSplitting]
      rw [hY]
      exact h

end UnitBasis

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
