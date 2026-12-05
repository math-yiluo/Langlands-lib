import Langlands.Shimura.Unitary.KottwitzSplitChartTestFunctions
import Langlands.Shimura.Unitary.KottwitzSplitChartSatakeWeights
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers

/-!
# The base change `f_j` at a split chart as a product of unramified base changes

Let `c` be an unramified chart of size `r + 1` above a prime `p` at which every place of `E`
splits in `K`, `D` a test datum and `B` a spherical base change datum for it, so that
`f_j = B.hom φ_j` is the spherical function on `G(ℚ_p)` whose Satake transform is that of `φ_j`
composed with the norm. In the coordinates `G(ℚ_p) ≃ Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`
(`baseCoordinates`), the main theorem `complexHeckeFunction_fj_eq_splitProductBaseChange` shows
that `f_j` is the product of the unramified base changes of the factor test functions of `φ_j`
(module `KottwitzSplitChartTestFunctions`): of degree `d_w` from `GL_{r+1}(L'_w)` to
`GL_{r+1}(K_w)` for the product of the factor test functions at `w`, and of degree `f j` from
`GL_1(L)` to `GL_1(ℚ_p)` for the multiplier test function.

Both sides are continuous, compactly supported and bi-invariant under the product of the
spherical subgroups, and their integrals against all products of normalized spherical sections
agree: for `f_j` by the module `KottwitzSplitChartSatakeWeights` and the extension-side
computation here (`sum_phi_splitExtensionWeight`, `splitBaseWeight_normCochar`), for the
product of base changes by the Satake characters of the factors
(`integral_baseChange_mul_section`). Such functions are separated by these integrals
(`splitBase_sphericalSeparation`, from `sphericalSeparation_generalLinear`). See the paired
Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uF

namespace Langlands.BaseChange

/-- Separation is transported along an isomorphism of topological groups carrying the measure
and the invariance set, when every weight on the source is the pullback of a weight on the
target. -/
theorem SphericalSeparation.of_equiv_map {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {G' : Type*} [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
    [BorelSpace G] [BorelSpace G'] {Z : Type*} {Z' : Type*} {μ : Measure G} {μ' : Measure G'}
    {K : Set G} {K' : Set G'} {Φ : Z → G → ℂ} {Φ' : Z' → G' → ℂ} (e : G ≃ₜ* G')
    (hμ : Measure.map e μ = μ') (hK : ∀ g, e g ∈ K' ↔ g ∈ K) (eZ : Z → Z')
    (hΦ : ∀ z g, Φ' (eZ z) (e g) = Φ z g) (h : SphericalSeparation μ K Φ) :
    SphericalSeparation μ' K' Φ' := by
  intro h' hc hcs hl hr hz
  let E : G ≃ᵐ G' := e.toHomeomorph.toMeasurableEquiv
  have hE : (E : G → G') = e := rfl
  have key : h' ∘ e = 0 := by
    refine h _ (hc.comp e.continuous) (hcs.comp_homeomorph e.toHomeomorph) ?_ ?_ ?_
    · intro k hk g
      change h' (e (k * g)) = h' (e g)
      rw [map_mul]
      exact hl _ ((hK k).mpr hk) _
    · intro k hk g
      change h' (e (g * k)) = h' (e g)
      rw [map_mul]
      exact hr _ ((hK k).mpr hk) _
    · intro z
      have hz' := hz (eZ z)
      rw [← hμ, ← hE, integral_map_equiv] at hz'
      refine Eq.trans ?_ hz'
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      change h' (e g) * Φ z g = h' (e g) * Φ' (eZ z) (e g)
      rw [hΦ]
  funext g'
  have hg := congrFun key (e.symm g')
  simpa using hg

/-- Separation passes to products, with the products of the weights, for weight parameter
types in arbitrary universes. -/
theorem SphericalSeparation.prod' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] {G₁ : Type*} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [T2Space G] [T2Space G₁] [SecondCountableTopology G]
    [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G] [BorelSpace G₁]
    {Z₀ : Type u} {Z₁ : Type v} {μ₀ : Measure G} {μ₁ : Measure G₁} [SigmaFinite μ₀]
    [SigmaFinite μ₁] [IsFiniteMeasureOnCompacts μ₀] [IsFiniteMeasureOnCompacts μ₁]
    {K₀ : Set G} {K₁ : Set G₁} (hK₀ : IsOpen K₀) (h1₀ : (1 : G) ∈ K₀) (h1₁ : (1 : G₁) ∈ K₁)
    {Φ₀ : Z₀ → G → ℂ} {Φ₁ : Z₁ → G₁ → ℂ} (hΦ₀ : ∀ z, Continuous (Φ₀ z))
    (hΦ₁ : ∀ z, Continuous (Φ₁ z)) (h₀ : SphericalSeparation μ₀ K₀ Φ₀)
    (h₁ : SphericalSeparation μ₁ K₁ Φ₁) :
    SphericalSeparation (μ₀.prod μ₁) (K₀ ×ˢ K₁)
      (fun (z : Z₀ × Z₁) (g : G × G₁) => Φ₀ z.1 g.1 * Φ₁ z.2 g.2) := by
  have h₀' : SphericalSeparation μ₀ K₀ (fun (z : ULift.{v} Z₀) => Φ₀ z.down) :=
    SphericalSeparation.of_equiv_map (ContinuousMulEquiv.refl G) Measure.map_id
      (fun _ => Iff.rfl) ULift.up (fun _ _ => rfl) h₀
  have h₁' : SphericalSeparation μ₁ K₁ (fun (z : ULift.{u} Z₁) => Φ₁ z.down) :=
    SphericalSeparation.of_equiv_map (ContinuousMulEquiv.refl G₁) Measure.map_id
      (fun _ => Iff.rfl) ULift.up (fun _ _ => rfl) h₁
  have h := SphericalSeparation.prod hK₀ h1₀ h1₁ (fun z : ULift.{v} Z₀ => hΦ₀ z.down)
    (fun z : ULift.{u} Z₁ => hΦ₁ z.down) h₀' h₁'
  exact SphericalSeparation.of_equiv_map (ContinuousMulEquiv.refl (G × G₁)) Measure.map_id
    (fun _ => Iff.rfl) (fun z : ULift.{v} Z₀ × ULift.{u} Z₁ => (ULift.down z.1, ULift.down z.2))
    (fun _ _ => rfl) h

/-- Separation passes to finite products indexed by any finite type, with the products of the
weights. -/
theorem SphericalSeparation.fintype_pi {ι : Type*} [Fintype ι] {G : ι → Type v}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, BorelSpace (G i)] {Z : ι → Type w} (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)]
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] (K : ∀ i, Set (G i)) (Φ : ∀ i, Z i → G i → ℂ)
    (hK : ∀ i, IsOpen (K i)) (h1 : ∀ i, (1 : G i) ∈ K i) (hΦ : ∀ i z, Continuous (Φ i z))
    (hsep : ∀ i, SphericalSeparation (μ i) (K i) (Φ i)) :
    SphericalSeparation (Measure.pi μ) (Set.univ.pi K)
      (fun (z : ∀ i, Z i) (g : ∀ i, G i) => ∏ i, Φ i (z i) (g i)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := SphericalSeparation.pi (Fintype.card ι) (G := fun k => G (e k))
    (Z := fun k => Z (e k)) (fun k => μ (e k)) (fun k => K (e k)) (fun k => Φ (e k))
    (fun k => hK (e k)) (fun k => h1 (e k)) (fun k => hΦ (e k)) (fun k => hsep (e k))
  let φ : (∀ i, G i) ≃* (∀ k, G (e.symm.symm k)) :=
    { Equiv.piCongrLeft' G e.symm with map_mul' := fun _ _ => rfl }
  let E' : (∀ k, G (e k)) ≃ₜ* (∀ i, G i) :=
    { toMulEquiv := φ.symm
      continuous_toFun := (Homeomorph.piCongrLeft (Y := G) e).continuous
      continuous_invFun := (Homeomorph.piCongrLeft (Y := G) e).symm.continuous }
  have hE' : ∀ g k, E' g (e k) = g k := fun g k => Equiv.piCongrLeft_apply_apply G e g k
  refine SphericalSeparation.of_equiv_map E' ((measurePreserving_piCongrLeft μ e).map_eq)
    (fun g => ?_) (Equiv.piCongrLeft Z e) (fun z g => ?_) h
  · simp only [Set.mem_univ_pi]
    constructor
    · intro hg k
      rw [← hE' g k]
      exact hg (e k)
    · intro hg i
      obtain ⟨k, rfl⟩ := e.surjective i
      rw [hE' g k]
      exact hg k
  · rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hE' g k, Equiv.piCongrLeft_apply_apply]

end Langlands.BaseChange

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence

section Periodic

/-- A sum over `P · d` consecutive values of a function of period `P` is `d` times the sum over
one period. -/
theorem sum_range_mul_of_periodic {f : ℕ → ℤ} {P : ℕ} (hf : ∀ n, f (n + P) = f n) (d : ℕ) :
    ∑ u ∈ Finset.range (P * d), f u = d * ∑ u ∈ Finset.range P, f u := by
  have hper : ∀ d u, f (P * d + u) = f u := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro u
      rw [Nat.mul_succ, show P * d + P + u = (P * d + u) + P by ring, hf, ih]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hper]
    push_cast
    ring

end Periodic

section SectionWeightOne

/-- On `GL_1` the section weight does not involve the residue cardinality. -/
theorem sphericalSectionWeight_fin_one (q : ℕ) (z : Fin 1 → ℂˣ) (ν : Fin 1 → ℤ) :
    sphericalSectionWeight (r := 0) q z ν = (z 0 : ℂ) ^ ν 0 := by
  have hρ : regularElementaryRho ν = 0 := by
    unfold regularElementaryRho
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    exact absurd hk.2 (by rw [show i = k from Fin.ext (by omega)]; exact lt_irrefl k)
  simp [sphericalSectionWeight, hρ]

end SectionWeightOne

section GenericSupport

/-- A function on a group whose nonzero values lie in finitely many left translates of a compact
set has compact support. -/
theorem hasCompactSupport_of_finite_translates {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] {U : Set P} (hU : IsCompact U) (S : Finset P)
    (h : P → ℂ) (hS : ∀ x, h x ≠ 0 → ∃ s ∈ S, s⁻¹ * x ∈ U) : HasCompactSupport h := by
  refine HasCompactSupport.intro (K := ⋃ s ∈ S, (s * ·) '' U)
    (S.isCompact_biUnion fun s _ => hU.image (continuous_const.mul continuous_id)) fun x hx => ?_
  by_contra hne
  obtain ⟨s, hs, hsx⟩ := hS x hne
  exact hx (Set.mem_biUnion hs ⟨s⁻¹ * x, hsx, by simp⟩)

/-- A product of compactly supported functions of the coordinates of
`(Π_i X_i) × Y` has compact support. -/
theorem hasCompactSupport_prod_apply_mul {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (f : ∀ i, X i → ℂ) (g : Y → ℂ) (hf : ∀ i, HasCompactSupport (f i))
    (hg : HasCompactSupport g) :
    HasCompactSupport (fun x : (∀ i, X i) × Y => (∏ i, f i (x.1 i)) * g x.2) := by
  refine HasCompactSupport.intro (K := (Set.univ.pi fun i => tsupport (f i)) ×ˢ tsupport g)
    ((isCompact_univ_pi fun i => hf i).prod hg) fun x hx => ?_
  simp only [Set.mem_prod, Set.mem_univ_pi, not_and_or, not_forall] at hx
  rcases hx with ⟨i, hi⟩ | hx
  · have h0 : f i (x.1 i) = 0 := image_eq_zero_of_notMem_tsupport hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

variable {G : Type*} [Group G] {J : Subgroup G}

/-- A rational Hecke function of a level is left invariant under the level. -/
theorem complexHeckeFunction_mul_left (f : LevelHecke.LevelHeckeAlgebra ℚ J) {k : G}
    (hk : k ∈ J) (g : G) : complexHeckeFunction f (k * g) = complexHeckeFunction f g := by
  unfold complexHeckeFunction
  have h : Langlands.Induction.permutation ℚ G (G ⧸ J) ℚ k⁻¹ f.1 = f.1 :=
    f.2 ⟨k⁻¹, inv_mem hk⟩
  have h' := congrArg (fun a : G ⧸ J →₀ ℚ => a (g : G ⧸ J)) h
  simp only [Langlands.Induction.permutation_apply, inv_inv] at h'
  rw [← h', MulAction.Quotient.smul_mk]
  rfl

/-- A rational Hecke function of a level is right invariant under the level. -/
theorem complexHeckeFunction_mul_right (f : LevelHecke.LevelHeckeAlgebra ℚ J) (g : G) {k : G}
    (hk : k ∈ J) : complexHeckeFunction f (g * k) = complexHeckeFunction f g := by
  unfold complexHeckeFunction
  rw [QuotientGroup.mk_mul_of_mem g hk]

end GenericSupport

section SphericalHeckeFunctions

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] {F' : PadicField.{uF} p} {r : ℕ}

/-- A spherical Hecke function is continuous. -/
theorem continuous_sphericalHeckeFunction (f : SphericalHeckeAlgebra F' r) :
    Continuous fun g => f g :=
  (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F' r) (sphericalOpenSubgroup F' r)
    (sphericalOpenSubgroup_isCompact F' r) f).val.continuous

/-- A spherical Hecke function has compact support. -/
theorem hasCompactSupport_sphericalHeckeFunction (f : SphericalHeckeAlgebra F' r) :
    HasCompactSupport fun g => f g :=
  (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F' r) (sphericalOpenSubgroup F' r)
    (sphericalOpenSubgroup_isCompact F' r) f).val.hasCompactSupport

/-- A spherical Hecke function is left invariant under the spherical subgroup. -/
theorem sphericalHeckeFunction_mul_left (f : SphericalHeckeAlgebra F' r)
    {k : GeneralLinear (r + 1) F'.Carrier}
    (hk : k ∈ sphericalOpenSubgroup F' r) (g : GeneralLinear (r + 1) F'.Carrier) :
    f (k * g) = f g :=
  (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F' r) (sphericalOpenSubgroup F' r)
    (sphericalOpenSubgroup_isCompact F' r) f).2.1 ⟨k, hk⟩ g

/-- A spherical Hecke function is right invariant under the spherical subgroup. -/
theorem sphericalHeckeFunction_mul_right (f : SphericalHeckeAlgebra F' r)
    (g : GeneralLinear (r + 1) F'.Carrier) {k : GeneralLinear (r + 1) F'.Carrier}
    (hk : k ∈ sphericalOpenSubgroup F' r) : f (g * k) = f g :=
  (Hecke.HeckeAlgebra.Corner.toBiInvariant (sphericalHaar F' r) (sphericalOpenSubgroup F' r)
    (sphericalOpenSubgroup_isCompact F' r) f).2.2 ⟨k, hk⟩ g

/-- The Satake character at `z` exists, and its value at a spherical Hecke function is the
integral of the function against the normalized spherical section at `z`. -/
theorem exists_satakeCharacter_integral (F' : PadicField.{uF} p) (z : Fin (r + 1) → ℂˣ) :
    ∃ ω : SphericalHeckeAlgebra F' r →ₐ[ℂ] ℂ, IsSatakeCharacter F' r (Eigenvalues.ofTuple z) ω ∧
      ∀ f : SphericalHeckeAlgebra F' r,
        ω f = ∫ g, f g * sphericalPrincipalSeriesSection F' z g ∂(sphericalHaar F' r) := by
  obtain ⟨ω, hω⟩ := (satakeCharacter p F' r).1 (Eigenvalues.ofTuple z)
  exact ⟨ω, hω, satakeCharacter_eq_integral_sphericalPrincipalSeriesSection F' z ω hω⟩

/-- The integral of a product of spherical Hecke functions against a normalized spherical
section is the product of the integrals. -/
theorem integral_listProd_ofFn_mul_section {m : ℕ} (ψ : Fin m → SphericalHeckeAlgebra F' r)
    (z : Fin (r + 1) → ℂˣ) :
    ∫ g, (List.ofFn ψ).prod g * sphericalPrincipalSeriesSection F' z g ∂(sphericalHaar F' r) =
      ∏ s, ∫ g, ψ s g * sphericalPrincipalSeriesSection F' z g ∂(sphericalHaar F' r) := by
  obtain ⟨ω, -, hω⟩ := exists_satakeCharacter_integral F' z
  simp only [← hω]
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Integration against normalized spherical sections turns unramified base change of degree `l`
into the substitution `z ↦ z^l` of the parameter. -/
theorem integral_baseChange_mul_section {E' : PadicField.{uU} p} {l : ℕ}
    {b : SphericalHeckeAlgebra E' r →ₐ[ℂ] SphericalHeckeAlgebra F' r}
    (hb : IsUnramifiedBaseChangeHom F' E' l r b) (f : SphericalHeckeAlgebra E' r)
    (z : Fin (r + 1) → ℂˣ) :
    ∫ g, b f g * sphericalPrincipalSeriesSection F' z g ∂(sphericalHaar F' r) =
      ∫ g, f g * sphericalPrincipalSeriesSection E' (fun i => z i ^ l) g ∂(sphericalHaar E' r) := by
  obtain ⟨ωF, hωF, hF⟩ := exists_satakeCharacter_integral F' z
  obtain ⟨ωE, hωE, hE⟩ := exists_satakeCharacter_integral E' (fun i => z i ^ l)
  have hωE' : IsSatakeCharacter E' r (Eigenvalues.power (Eigenvalues.ofTuple z) l) ωE := by
    rw [Eigenvalues.power_ofTuple]
    exact hωE
  rw [← hF, ← hE, ← hb _ ωF ωE hωF hωE']
  rfl

end SphericalHeckeFunctions

section ExtensionIwasawa

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- The entries of the twisted coordinates, moved by geometric Frobenius, are the geometric
coordinates at the Frobenius-moved label. -/
theorem geometricFrobenius_pow_factorCoordinates (w : UpperPlace E K p)
    (s : Fin ((F w).m + 1)) (δ : D.ExtensionPoints) (k l : Fin (r + 1)) :
    (geometricFrobenius p ^ (s : ℕ))
        (factorFieldVal D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)
          ((factorCoordinates D hsplit F w δ s).val k l)) =
      pointMatrices D.geometric (D.extension.embedding.restrictScalars ℚ) δ
        ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k l := by
  rw [← geometricFrobenius_pow_factorTensorEmbedding D.geometric D hsplit (Nat.succ_pos r) w s δ
    k l]
  congr 1
  change factorFieldVal _ _ _ (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc'
    (upperFactor D hsplit w δ) s k l) = _
  rw [cyclicProductGLCoordinates_apply_apply, (F w).hcoord, factorFieldVal_factorProjection,
    factorFrobeniusOver_pow_apply]

/-- The twisted coordinates of an Iwasawa representative `t u` of a cocharacter `b` are upper
triangular, with diagonal `p ^ b_{Frob^s ℓ_w, k}` in the `s`-th coordinate. -/
theorem factorCoordinates_iwasawa {b : Cocharacter E (r + 1)} {t u : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (hu : IsUpperUnipotent D.geometric (D.extension.embedding.restrictScalars ℚ) u)
    (w : UpperPlace E K p) (s : Fin ((F w).m + 1)) :
    (factorCoordinates D hsplit F w (t * u) s).val.IsUpperTriangular ∧
      ∀ k, (factorCoordinates D hsplit F w (t * u) s).val k k =
        (p : (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) ^
          labelledExponent hΦ b ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k := by
  let ι := (geometricFrobenius p ^ (s : ℕ)).toRingHom.comp
    (factorFieldVal D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).toRingHom
  have hι : Function.Injective ι :=
    (geometricFrobenius p ^ (s : ℕ)).injective.comp (factorFieldVal_injective D w.1 _)
  have hent (k l : Fin (r + 1)) : ι ((factorCoordinates D hsplit F w (t * u) s).val k l) =
      (p : PadicAlgCl p) ^ labelledExponent hΦ b
          ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k *
        pointMatrices D.geometric (D.extension.embedding.restrictScalars ℚ) u
          ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k l := by
    change (geometricFrobenius p ^ (s : ℕ)) (factorFieldVal D w.1 _ _) = _
    rw [geometricFrobenius_pow_factorCoordinates, pointMatrices_mul,
      cocharacterPoint_coordinates hΦ D.geometric _ ht, Matrix.diagonal_mul]
  refine ⟨fun k l hlk => hι ?_, fun k => hι ?_⟩
  · rw [hent, hu.2.2 _ k l hlk, mul_zero, map_zero]
  · rw [hent, hu.2.1, mul_one, map_zpow₀, map_natCast]

/-- The multiplier coordinate of an Iwasawa representative `t u` of `b` is `p ^ b_0`. -/
theorem multiplierFactor_iwasawa {b : Cocharacter E (r + 1)} {t u : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (hu : IsUpperUnipotent D.geometric (D.extension.embedding.restrictScalars ℚ) u)
    (k l : Fin 1) :
    (D.multiplierFactor (t * u)).val k l = (p : D.extension.field.Carrier) ^ b.1 := by
  have hm : ((AlgebraInvolution.Points.multiplier σ.rationalInvolution D.extension.field.Carrier
      (t * u) : (D.extension.field.Carrier)ˣ) : D.extension.field.Carrier) =
      (p : D.extension.field.Carrier) ^ b.1 := by
    rw [map_mul, hu.1, mul_one]
    apply (D.extension.embedding.restrictScalars ℚ).toRingHom.injective
    change (D.extension.embedding.restrictScalars ℚ) _ = (D.extension.embedding.restrictScalars ℚ) _
    rw [map_zpow₀, map_natCast]
    exact ht.1
  rw [Subsingleton.elim k l]
  simp only [TestDatum.multiplierFactor, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map]
  convert hm using 1
  exact Matrix.diagonal_apply_eq _ l

/-- The projection to the factor field of the Frobenius translates of a diagonal entry of a
cocharacter point. -/
theorem factorProjection_cocharacterPoint {b : Cocharacter E (r + 1)} {t : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (w : UpperPlace E K p) (n : ℕ) (k : Fin (r + 1)) :
    factorProjection D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)
        ((factorFrobeniusOver D w.1 ^ n)
          ((upperFactor D hsplit w t : Matrix (Fin (r + 1)) (Fin (r + 1))
            (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) k k)) =
      (p : (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) ^
        labelledExponent hΦ b ((frobeniusPerm K p θ ^ n) (placeLabel p θ w.1)) k := by
  apply factorFieldVal_injective D w.1 _
  apply (geometricFrobenius p ^ n).injective
  rw [factorFieldVal_factorProjection, factorFrobeniusOver_pow_apply,
    geometricFrobenius_pow_factorTensorEmbedding D.geometric D hsplit (Nat.succ_pos r) w n t k k,
    cocharacterPoint_coordinates hΦ D.geometric _ ht, Matrix.diagonal_apply_eq]
  simp only [map_zpow₀, map_natCast]

include hsplit in
/-- The labelled exponents of a cocharacter of the extension group are periodic along the
Frobenius orbit of the chosen label of `w`, with period the number of factor coordinates. -/
theorem labelledExponent_periodic {b : Cocharacter E (r + 1)} {t : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (w : UpperPlace E K p) (n : ℕ) (k : Fin (r + 1)) :
    labelledExponent hΦ b ((frobeniusPerm K p θ ^ (n + ((F w).m + 1))) (placeLabel p θ w.1)) k =
      labelledExponent hΦ b ((frobeniusPerm K p θ ^ n) (placeLabel p θ w.1)) k := by
  set e := placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1
  set x := (upperFactor D hsplit w t : Matrix (Fin (r + 1)) (Fin (r + 1))
    (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) k k
  have hwrap : factorProjection D w.1 e ((factorFrobeniusOver D w.1 ^ (n + ((F w).m + 1))) x) =
      (F w).τ (factorProjection D w.1 e ((factorFrobeniusOver D w.1 ^ n) x)) := by
    have h := (F w).hwrap ((factorFrobeniusOver D w.1 ^ n) x)
    rw [(F w).hcoord, (F w).hcoord, Fin.val_last, Fin.val_zero, pow_zero, AlgEquiv.one_apply,
      ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ, ← pow_add] at h
    rw [← h, add_comm n]
  rw [factorProjection_cocharacterPoint hΦ D hsplit ht w, factorProjection_cocharacterPoint hΦ D
    hsplit ht w, map_zpow₀, map_natCast] at hwrap
  have hram := factorField_ramificationIndex D w.1 e D.cmUnramified
    (placeLabelAlgHom_mem_iff D.geometric _ w.1)
  have h := congrArg (factorField D w.1 e).canonicalTopologicalData.ord hwrap
  rwa [ord_prime_zpow hram, ord_prime_zpow hram] at h

include hsplit in
/-- The sum of the labelled exponents along `f j` Frobenius steps is `d` times their sum over
the `m + 1` factor coordinates. -/
theorem sum_range_labelledExponent {b : Cocharacter E (r + 1)} {t : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (w : UpperPlace E K p) (k : Fin (r + 1)) :
    ∑ u ∈ Finset.range (localDegree p θ nfun * j),
        labelledExponent hΦ b ((frobeniusPerm K p θ ^ u) (placeLabel p θ w.1)) k =
      (F w).d * ∑ s : Fin ((F w).m + 1),
        labelledExponent hΦ b ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k := by
  rw [← (F w).hmd, sum_range_mul_of_periodic (labelledExponent_periodic hΦ D hsplit F ht w · k),
    Finset.sum_range (fun s =>
      labelledExponent hΦ b ((frobeniusPerm K p θ ^ s) (placeLabel p θ w.1)) k)]

/-- The residue field of the factor field has `q_w ^ d` elements. -/
theorem factorField_residueCardinality (w : UpperPlace E K p) :
    (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r)
        w.1)).canonicalTopologicalData.residueCardinality =
      (splitPlaceField w.1).canonicalTopologicalData.residueCardinality ^ (F w).d := by
  have : FiniteDimensional (splitPlaceField w.1).Carrier
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier :=
    (F w).hτ.1
  rw [PadicField.TopologicalData.residueCardinality_eq_pow_finrank
    (splitPlaceField w.1).canonicalTopologicalData _
    (by rw [factorField_ramificationIndex D w.1 _ D.cmUnramified
          (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1),
        splitPlaceField_ramificationIndex w.1 D.cmUnramified _
          (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)]),
    (F w).hτ.2.1]

/-- The extension-side weight of a cocharacter `b`: the product over the upper places `w` and the
twisted coordinates `s` of the section weights, for the factor field, of the labelled exponents
of `b` at the label `Frob^s ℓ_w`, times the section weight of the multiplier exponent. -/
def splitExtensionWeight (y : UpperPlace E K p → Fin (r + 1) → ℂˣ) (y₁ : Fin 1 → ℂˣ)
    (b : Cocharacter E (r + 1)) : ℂ :=
  (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
      sphericalSectionWeight
        (factorField D w.1
          (placeLabelAlgHom D.geometric
            (Nat.succ_pos r) w.1)).canonicalTopologicalData.residueCardinality
        (y w)
        (fun k => labelledExponent hΦ b ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k)) *
    sphericalSectionWeight D.extension.field.canonicalTopologicalData.residueCardinality y₁
      (fun _ => b.1)

include hsplit in
/-- The base weight of the norm of a cocharacter `b` of the extension group, for parameters
`z_w` and `z₁`, is the extension weight of `b` for the parameters `z_w ^ d_w` and `z₁ ^ (f j)`. -/
theorem splitBaseWeight_normCochar {b : Cocharacter E (r + 1)} {t : D.ExtensionPoints}
    (ht : IsCocharacterPoint hΦ D.geometric (D.extension.embedding.restrictScalars ℚ) b t)
    (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ) :
    splitBaseWeight θ hΦ z z₁
        (normCochar (r + 1) (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j) b) =
      splitExtensionWeight hΦ D F (fun w k => z w k ^ (F w).d)
        (fun k => z₁ k ^ (localDegree p θ nfun * j)) b := by
  unfold splitBaseWeight splitExtensionWeight
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    have hν : (fun k => labelledExponent hΦ (normCochar (r + 1) (frobeniusCMPerm hΦ θ)
        (localDegree p θ nfun * j) b) (placeLabel p θ w.1) k) =
        (F w).d • ∑ s : Fin ((F w).m + 1), fun k =>
          labelledExponent hΦ b ((frobeniusPerm K p θ ^ (s : ℕ)) (placeLabel p θ w.1)) k := by
      funext k
      rw [labelledExponent_normCochar, sum_range_labelledExponent hΦ D hsplit F ht w k]
      simp only [Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul]
    have hq : 0 < (splitPlaceField w.1).canonicalTopologicalData.residueCardinality ^ (F w).d :=
      pow_pos (lt_trans Nat.zero_lt_one
        (splitPlaceField w.1).canonicalTopologicalData.residueCardinality_gt_one) _
    rw [hν, sphericalSectionWeight_nsmul, sphericalSectionWeight_sum hq,
      factorField_residueCardinality D F w]
  · simp only [sphericalSectionWeight_fin_one, normCochar_fst, Units.val_pow_eq_pow_val]
    rw [zpow_mul, zpow_natCast]

/-- The coordinates of the extension group at a split prime: the twisted factor coordinates of
the upper components, and the multiplier. -/
abbrev SplitExtensionProduct :=
  (∀ w : UpperPlace E K p, Fin ((F w).m + 1) → GeneralLinear (r + 1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) ×
    GeneralLinear 1 D.extension.field.Carrier

/-- The extension group at a split prime in twisted factor coordinates, algebraically. -/
def splitExtensionCoordinates : D.ExtensionPoints ≃* SplitExtensionProduct D F :=
  (extensionCoordinatesMulEquiv D hsplit).trans
    (MulEquiv.prodCongr (MulEquiv.piCongrRight fun w =>
      (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc').toMulEquiv)
      (MulEquiv.refl _))

/-- The coordinates at an upper place `w` are the twisted factor coordinates. -/
theorem splitExtensionCoordinates_fst (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    (splitExtensionCoordinates D hsplit F δ).1 w = factorCoordinates D hsplit F w δ := by
  change cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc'
    ((extensionCoordinatesMulEquiv D hsplit δ).1 w) = _
  rw [extensionCoordinatesMulEquiv_fst]
  rfl

/-- The last coordinate is the multiplier. -/
theorem splitExtensionCoordinates_snd (δ : D.ExtensionPoints) :
    (splitExtensionCoordinates D hsplit F δ).2 = D.multiplierFactor δ :=
  extensionCoordinatesMulEquiv_snd D hsplit δ

/-- The level of the coordinate group: the product of the spherical subgroups. -/
def splitExtensionLevel : Subgroup (SplitExtensionProduct D F) where
  carrier := {x | (∀ w s, x.1 w s ∈ Correspondence.sphericalSubgroup
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r) ∧
    x.2 ∈ Correspondence.sphericalSubgroup D.extension.field 0}
  mul_mem' ha hb := ⟨fun w s => mul_mem (ha.1 w s) (hb.1 w s), mul_mem ha.2 hb.2⟩
  one_mem' := ⟨fun _ _ => one_mem _, one_mem _⟩
  inv_mem' ha := ⟨fun w s => inv_mem (ha.1 w s), inv_mem ha.2⟩

/-- Membership in the level of the coordinate group, coordinatewise. -/
theorem mem_splitExtensionLevel_iff (x : SplitExtensionProduct D F) :
    x ∈ splitExtensionLevel D F ↔
      (∀ w s, x.1 w s ∈ Correspondence.sphericalSubgroup
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r) ∧
      x.2 ∈ Correspondence.sphericalSubgroup D.extension.field 0 :=
  Iff.rfl

/-- The extension level corresponds to the product of the spherical subgroups. -/
theorem splitExtensionCoordinates_mem_iff (δ : D.ExtensionPoints) :
    splitExtensionCoordinates D hsplit F δ ∈ splitExtensionLevel D F ↔
      δ ∈ D.extensionSubgroup := by
  rw [mem_splitExtensionLevel_iff, mem_extensionSubgroup_iff_factorCoordinates D hsplit F,
    splitExtensionCoordinates_snd]
  refine and_congr (forall_congr' fun w => forall_congr' fun s => ?_) Iff.rfl
  rw [splitExtensionCoordinates_fst]
  rfl

/-- The product of the normalized spherical sections of the factors of the coordinate group, with
parameter `y_w` on every twisted coordinate at `w` and `y₁` on the multiplier. -/
def splitExtensionSection (y : UpperPlace E K p → Fin (r + 1) → ℂˣ) (y₁ : Fin 1 → ℂˣ)
    (x : SplitExtensionProduct D F) : ℂ :=
  (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
      sphericalPrincipalSeriesSection
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (y w) (x.1 w s)) *
    sphericalPrincipalSeriesSection D.extension.field y₁ x.2

/-- The product section is right invariant under the level of the coordinate group. -/
theorem splitExtensionSection_mul_right (y : UpperPlace E K p → Fin (r + 1) → ℂˣ)
    (y₁ : Fin 1 → ℂˣ) (x k : SplitExtensionProduct D F) (hk : k ∈ splitExtensionLevel D F) :
    splitExtensionSection D F y y₁ (x * k) = splitExtensionSection D F y y₁ x := by
  rw [mem_splitExtensionLevel_iff] at hk
  unfold splitExtensionSection
  congr 1
  · refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun s _ => ?_
    exact sphericalPrincipalSeriesSection_rightInvariant _ (y w) (x.1 w s) ⟨k.1 w s, hk.1 w s⟩
  · exact sphericalPrincipalSeriesSection_rightInvariant D.extension.field y₁ x.2 ⟨k.2, hk.2⟩

/-- The canonical ramification index of the unramified extension `L` is one. -/
theorem extension_canonical_ramificationIndex :
    D.extension.field.canonicalTopologicalData.ramificationIndex = 1 :=
  (Langlands.LocalClassField.FiniteArtinSystemExistence.ramificationIndex_eq_canonical
    _ D.extension.localData).symm.trans D.extension.unramified

/-- The product section at the coordinates of a representative of a coset of the extension level
is the extension weight of the coset's Iwasawa exponent. -/
theorem splitExtensionSection_out
    (I : IwasawaExponents hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      D.extensionSubgroup)
    (y : UpperPlace E K p → Fin (r + 1) → ℂˣ) (y₁ : Fin 1 → ℂˣ)
    (q : D.ExtensionPoints ⧸ D.extensionSubgroup) :
    splitExtensionSection D F y y₁ (splitExtensionCoordinates D hsplit F q.out) =
      splitExtensionWeight hΦ D F y y₁ (I.exponent q) := by
  obtain ⟨t, u, ht, hu, hq⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul D.extensionSubgroup (t * u)
  have hq' : q.out = t * u * k := by rw [hq]; exact hk
  rw [hq', map_mul, splitExtensionSection_mul_right _ _ _ _ _ _
    ((splitExtensionCoordinates_mem_iff D hsplit F k).mpr k.2)]
  unfold splitExtensionSection splitExtensionWeight
  congr 1
  · refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun s _ => ?_
    rw [splitExtensionCoordinates_fst]
    obtain ⟨hup, hdiag⟩ := factorCoordinates_iwasawa hΦ D hsplit F ht hu w s
    refine sphericalPrincipalSeriesSection_of_isUpperTriangular _ r (y w) _ hup _ fun k => ?_
    rw [hdiag k]
    exact ord_prime_zpow (factorField_ramificationIndex D w.1 _ D.cmUnramified
      (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)) _
  · rw [splitExtensionCoordinates_snd]
    refine sphericalPrincipalSeriesSection_of_isUpperTriangular _ 0 y₁ _
      (fun k l hlk => absurd hlk (by rw [show k = l from Fin.ext (by omega)]; exact lt_irrefl _))
      _ fun k => ?_
    rw [multiplierFactor_iwasawa hΦ D ht hu k k]
    exact ord_prime_zpow (extension_canonical_ramificationIndex D) _

/-- The coset spaces of the extension level and of the level of the coordinate group
correspond. -/
def splitExtensionQuotientEquiv :
    D.ExtensionPoints ⧸ D.extensionSubgroup ≃
      SplitExtensionProduct D F ⧸ splitExtensionLevel D F :=
  Quotient.congr (splitExtensionCoordinates D hsplit F).toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change _ ↔
      (splitExtensionCoordinates D hsplit F a)⁻¹ * splitExtensionCoordinates D hsplit F b ∈ _
    rw [← map_inv, ← map_mul, splitExtensionCoordinates_mem_iff]

/-- The correspondence of coset spaces on the coset of a point. -/
theorem splitExtensionQuotientEquiv_mk (δ : D.ExtensionPoints) :
    splitExtensionQuotientEquiv D hsplit F (δ : D.ExtensionPoints ⧸ D.extensionSubgroup) =
      (splitExtensionCoordinates D hsplit F δ :
        SplitExtensionProduct D F ⧸ splitExtensionLevel D F) :=
  rfl

/-- The inverse correspondence of coset spaces on the coset of a point. -/
theorem splitExtensionQuotientEquiv_symm_mk (x : SplitExtensionProduct D F) :
    (splitExtensionQuotientEquiv D hsplit F).symm
        (x : SplitExtensionProduct D F ⧸ splitExtensionLevel D F) =
      ((splitExtensionCoordinates D hsplit F).symm x :
        D.ExtensionPoints ⧸ D.extensionSubgroup) := by
  rw [Equiv.symm_apply_eq, splitExtensionQuotientEquiv_mk, MulEquiv.apply_symm_apply]

end ExtensionIwasawa

section ExtensionIntegral

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

local instance splitCoordinateGeneralLinearSecondCountable (F' : PadicField.{uF} p)
    (m : ℕ) : SecondCountableTopology (GeneralLinear m F'.Carrier) :=
  padicGeneralLinear_secondCountable F' m

local instance splitCoordinateGeneralLinearLocallyCompact (F' : PadicField.{uF} p)
    (m : ℕ) : LocallyCompactSpace (GeneralLinear m F'.Carrier) :=
  F'.canonicalGeneralLinearLocallyCompactSpace m

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- The product of the normalized spherical Haar measures on the coordinate group. -/
def splitExtensionHaar : Measure (SplitExtensionProduct D F) :=
  (Measure.pi fun w : UpperPlace E K p => Measure.pi fun _ : Fin ((F w).m + 1) =>
    sphericalHaar (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r).prod
    (sphericalHaar D.extension.field 0)

/-- The level of the coordinate group as a product set. -/
theorem splitExtensionLevel_eq :
    (splitExtensionLevel D F : Set (SplitExtensionProduct D F)) =
      (Set.univ.pi fun w : UpperPlace E K p => Set.univ.pi fun _ : Fin ((F w).m + 1) =>
        (Correspondence.sphericalSubgroup
          (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r :
            Set (GeneralLinear (r + 1)
              (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier))) ×ˢ
        (Correspondence.sphericalSubgroup D.extension.field 0 :
          Set (GeneralLinear 1 D.extension.field.Carrier)) := by
  ext x
  simp only [SetLike.mem_coe, mem_splitExtensionLevel_iff, Set.mem_prod, Set.mem_univ_pi]

/-- The level of the coordinate group is open. -/
theorem isOpen_splitExtensionLevel :
    IsOpen (splitExtensionLevel D F : Set (SplitExtensionProduct D F)) := by
  rw [splitExtensionLevel_eq]
  exact (isOpen_set_pi Set.finite_univ fun w _ => isOpen_set_pi Set.finite_univ fun _ _ =>
    (sphericalOpenSubgroup _ r).isOpen).prod (sphericalOpenSubgroup _ 0).isOpen

/-- The product measure gives the level of the coordinate group volume one. -/
theorem splitExtensionHaar_level :
    splitExtensionHaar D F (splitExtensionLevel D F : Set (SplitExtensionProduct D F)) = 1 := by
  rw [splitExtensionLevel_eq, splitExtensionHaar, Measure.prod_prod, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [show (sphericalHaar D.extension.field 0) (Correspondence.sphericalSubgroup
    D.extension.field 0 : Set (GeneralLinear 1 D.extension.field.Carrier)) = 1 from
    sphericalHaar_self D.extension.field 0, mul_one]
  refine Finset.prod_eq_one fun w _ => Finset.prod_eq_one fun _ _ => ?_
  exact sphericalHaar_self _ r

/-- The product measure on the coordinate group is a Haar measure. -/
theorem splitExtensionHaar_isHaarMeasure : (splitExtensionHaar D F).IsHaarMeasure := by
  unfold splitExtensionHaar
  have h1 : ∀ w : UpperPlace E K p, (Measure.pi fun _ : Fin ((F w).m + 1) =>
      sphericalHaar (factorField D w.1
        (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r).IsHaarMeasure :=
    fun w => inferInstance
  have h2 : (Measure.pi fun w : UpperPlace E K p => Measure.pi fun _ : Fin ((F w).m + 1) =>
      sphericalHaar (factorField D w.1
        (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r).IsHaarMeasure :=
    inferInstance
  infer_instance

/-- The product measure on the coordinate group is left invariant. -/
theorem splitExtensionHaar_isMulLeftInvariant : (splitExtensionHaar D F).IsMulLeftInvariant := by
  have := splitExtensionHaar_isHaarMeasure D F
  infer_instance

/-- The sum of the coefficients of `φ_j` weighted by the extension weights of the Iwasawa
exponents is the product of the integrals of the factor test functions against the normalized
spherical sections. -/
theorem sum_phi_splitExtensionWeight
    (I : IwasawaExponents hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      D.extensionSubgroup)
    (y : UpperPlace E K p → Fin (r + 1) → ℂˣ) (y₁ : Fin 1 → ℂˣ) :
    (D.phi.val.sum fun q a => (a : ℂ) * splitExtensionWeight hΦ D F y y₁ (I.exponent q)) =
      (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
        ∫ g, factorTestFunction D hsplit F w s g *
          sphericalPrincipalSeriesSection _ (y w) g ∂(sphericalHaar _ r)) *
        ∫ g, multiplierTestFunction D g * sphericalPrincipalSeriesSection D.extension.field y₁ g
          ∂(sphericalHaar D.extension.field 0) := by
  classical
  have := splitExtensionHaar_isMulLeftInvariant D F
  let aX := Finsupp.equivMapDomain (splitExtensionQuotientEquiv D hsplit F) D.phi.val
  have h1 : (D.phi.val.sum fun q a => (a : ℂ) * splitExtensionWeight hΦ D F y y₁ (I.exponent q)) =
      ∑ q' ∈ aX.support, ((aX q' : ℚ) : ℂ) * splitExtensionSection D F y y₁ q'.out := by
    rw [show aX.support = D.phi.val.support.map (splitExtensionQuotientEquiv D hsplit F).toEmbedding
      from rfl, Finset.sum_map]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.coe_toEmbedding, aX, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    rw [← splitExtensionSection_out hΦ D hsplit F I y y₁ q]
    congr 1
    have heq : splitExtensionQuotientEquiv D hsplit F q =
        (splitExtensionCoordinates D hsplit F q.out :
          SplitExtensionProduct D F ⧸ splitExtensionLevel D F) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact splitExtensionQuotientEquiv_mk D hsplit F q.out
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (splitExtensionLevel D F)
      (splitExtensionCoordinates D hsplit F q.out)
    rw [heq, hh, splitExtensionSection_mul_right D F y y₁ _ _ h.2]
  have h2 := integral_cosetFunction_mul (isOpen_splitExtensionLevel D F) (splitExtensionHaar D F)
    (splitExtensionHaar_level D F) aX (splitExtensionSection D F y y₁)
    (fun g k hk => splitExtensionSection_mul_right D F y y₁ g k hk)
  rw [h1, ← h2]
  have h3 : ∀ x : SplitExtensionProduct D F,
      ((aX (x : SplitExtensionProduct D F ⧸ splitExtensionLevel D F) : ℚ) : ℂ) *
          splitExtensionSection D F y y₁ x =
        (fun u : (∀ w : UpperPlace E K p, Fin ((F w).m + 1) → GeneralLinear (r + 1)
            (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) =>
          ∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
            factorTestFunction D hsplit F w s (u w s) *
              sphericalPrincipalSeriesSection _ (y w) (u w s)) x.1 *
        (fun g : GeneralLinear 1 D.extension.field.Carrier =>
          multiplierTestFunction D g * sphericalPrincipalSeriesSection D.extension.field y₁ g)
          x.2 := by
    intro x
    have hx : ((aX (x : SplitExtensionProduct D F ⧸ splitExtensionLevel D F) : ℚ) : ℂ) =
        complexHeckeFunction D.phi ((splitExtensionCoordinates D hsplit F).symm x) := by
      simp only [aX, Finsupp.equivMapDomain_apply]
      rw [splitExtensionQuotientEquiv_symm_mk]
      rfl
    rw [hx, complexHeckeFunction_phi_eq_prod D hsplit F]
    simp only [← splitExtensionCoordinates_fst D hsplit F,
      ← splitExtensionCoordinates_snd D hsplit F, MulEquiv.apply_symm_apply]
    unfold splitExtensionSection
    simp only [Finset.prod_mul_distrib]
    ring
  have hprod := integral_prod_mul (μ := Measure.pi fun w : UpperPlace E K p =>
      Measure.pi fun _ : Fin ((F w).m + 1) =>
        sphericalHaar (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r)
    (ν := sphericalHaar D.extension.field 0)
    (fun u : (∀ w : UpperPlace E K p, Fin ((F w).m + 1) → GeneralLinear (r + 1)
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) =>
      ∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
        factorTestFunction D hsplit F w s (u w s) * sphericalPrincipalSeriesSection _ (y w) (u w s))
    (fun g : GeneralLinear 1 D.extension.field.Carrier =>
      multiplierTestFunction D g * sphericalPrincipalSeriesSection D.extension.field y₁ g)
  rw [integral_congr_ae (ae_of_all _ h3)]
  refine hprod.trans ?_
  refine congrArg₂ (· * ·) ((integral_fintype_prod_eq_prod (fun (w : UpperPlace E K p)
      (v : Fin ((F w).m + 1) → GeneralLinear (r + 1)
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) =>
      ∏ s : Fin ((F w).m + 1), factorTestFunction D hsplit F w s (v s) *
        sphericalPrincipalSeriesSection _ (y w) (v s))).trans ?_) rfl
  refine Finset.prod_congr rfl fun w _ => ?_
  exact integral_fintype_prod_eq_prod (fun (s : Fin ((F w).m + 1))
    (g : GeneralLinear (r + 1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)).Carrier) =>
    factorTestFunction D hsplit F w s g * sphericalPrincipalSeriesSection _ (y w) g)

end ExtensionIntegral

section BaseSeparation

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {p : ℕ} [Fact p.Prime]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local instance baseSeparationGeneralLinearSecondCountable (F' : PadicField.{uF} p)
    (m : ℕ) : SecondCountableTopology (GeneralLinear m F'.Carrier) :=
  padicGeneralLinear_secondCountable F' m

local instance baseSeparationGeneralLinearLocallyCompact (F' : PadicField.{uF} p)
    (m : ℕ) : LocallyCompactSpace (GeneralLinear m F'.Carrier) :=
  F'.canonicalGeneralLinearLocallyCompactSpace m

variable (E K p) (r : ℕ)

/-- The product of the spherical subgroups in `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`. -/
def splitBaseLevelSet :
    Set ((∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) :=
  (Set.univ.pi fun w : UpperPlace E K p =>
      (sphericalOpenSubgroup (splitPlaceField w.1) r :
        Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier))) ×ˢ
    (sphericalOpenSubgroup (PadicField.rational p) 0 :
      Set (GeneralLinear 1 (PadicField.rational p).Carrier))

/-- Membership in the product of the spherical subgroups, coordinatewise. -/
theorem mem_splitBaseLevelSet_iff
    (x : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) :
    x ∈ splitBaseLevelSet E K p r ↔
      (∀ w : UpperPlace E K p, x.1 w ∈ sphericalOpenSubgroup (splitPlaceField w.1) r) ∧
        x.2 ∈ sphericalOpenSubgroup (PadicField.rational p) 0 := by
  simp only [splitBaseLevelSet, Set.mem_prod, Set.mem_univ_pi, SetLike.mem_coe]

/-- The product of the spherical subgroups is open. -/
theorem isOpen_splitBaseLevelSet : IsOpen (splitBaseLevelSet E K p r) :=
  (isOpen_set_pi Set.finite_univ fun _ _ => (sphericalOpenSubgroup _ r).isOpen).prod
    (sphericalOpenSubgroup _ 0).isOpen

/-- The product of the spherical subgroups is compact. -/
theorem isCompact_splitBaseLevelSet : IsCompact (splitBaseLevelSet E K p r) :=
  (isCompact_univ_pi fun _ => sphericalOpenSubgroup_isCompact _ r).prod
    (sphericalOpenSubgroup_isCompact _ 0)

/-- The product of the spherical subgroups contains the identity. -/
theorem one_mem_splitBaseLevelSet : (1 : (∀ w : UpperPlace E K p,
    GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) ∈ splitBaseLevelSet E K p r :=
  (mem_splitBaseLevelSet_iff E K p r 1).mpr ⟨fun _ => one_mem _, one_mem _⟩

/-- The products of the normalized spherical sections separate the continuous, compactly
supported functions on `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` that are bi-invariant under the
product of the spherical subgroups. -/
theorem splitBase_sphericalSeparation :
    SphericalSeparation (baseProductHaar p E K r) (splitBaseLevelSet E K p r)
      (fun (zz : (UpperPlace E K p → Fin (r + 1) → ℂˣ) × (Fin 1 → ℂˣ)) =>
        splitBaseSection r zz.1 zz.2) := by
  have hpi : SphericalSeparation
      (Measure.pi fun w : UpperPlace E K p => sphericalHaar (splitPlaceField w.1) r)
      (Set.univ.pi fun w : UpperPlace E K p =>
        (sphericalOpenSubgroup (splitPlaceField w.1) r :
          Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)))
      (fun (z : UpperPlace E K p → Fin (r + 1) → ℂˣ)
          (g : ∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) =>
        ∏ w, sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) (g w)) :=
    SphericalSeparation.fintype_pi
      (fun w : UpperPlace E K p => sphericalHaar (splitPlaceField w.1) r)
      (fun w : UpperPlace E K p =>
        (sphericalOpenSubgroup (splitPlaceField w.1) r :
          Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)))
      (fun w : UpperPlace E K p => sphericalPrincipalSeriesSection (splitPlaceField w.1))
      (fun _ => (sphericalOpenSubgroup _ r).isOpen) (fun _ => one_mem _)
      (fun _ z => continuous_sphericalPrincipalSeriesSection _ r z)
      (fun _ => sphericalSeparation_generalLinear _ r)
  have h₁ : SphericalSeparation (sphericalHaar (PadicField.rational p) 0)
      (sphericalOpenSubgroup (PadicField.rational p) 0 :
        Set (GeneralLinear 1 (PadicField.rational p).Carrier))
      (fun z : Fin 1 → ℂˣ => sphericalPrincipalSeriesSection (PadicField.rational p) z) :=
    sphericalSeparation_generalLinear _ 0
  have hK₀ : IsOpen (Set.univ.pi fun w : UpperPlace E K p =>
      (sphericalOpenSubgroup (splitPlaceField w.1) r :
        Set (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier))) :=
    isOpen_set_pi Set.finite_univ fun _ _ => (sphericalOpenSubgroup _ r).isOpen
  have hc₀ : ∀ z : UpperPlace E K p → Fin (r + 1) → ℂˣ, Continuous
      (fun g : ∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier =>
        ∏ w, sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) (g w)) := fun z =>
    continuous_finsetProd _ fun w _ =>
      (continuous_sphericalPrincipalSeriesSection _ r (z w)).comp (continuous_apply w)
  have hprod := SphericalSeparation.prod' hK₀ (Set.mem_univ_pi.mpr fun _ => one_mem _)
    (one_mem _) hc₀ (fun z => continuous_sphericalPrincipalSeriesSection _ 0 z) hpi h₁
  exact hprod

end BaseSeparation

section HeckeIdentification

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel


local instance identificationGeneralLinearSecondCountable (F' : PadicField.{uF} p)
    (m : ℕ) : SecondCountableTopology (GeneralLinear m F'.Carrier) :=
  padicGeneralLinear_secondCountable F' m

local instance identificationGeneralLinearLocallyCompact (F' : PadicField.{uF} p)
    (m : ℕ) : LocallyCompactSpace (GeneralLinear m F'.Carrier) :=
  F'.canonicalGeneralLinearLocallyCompactSpace m

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- The product of the unramified base changes, to `GL_{r+1}(K_w)`, of the products of the
factor test functions at the upper places `w`, and of the base change to `GL_1(ℚ_p)` of the
multiplier test function. -/
def splitProductBaseChange
    (b : ∀ w : UpperPlace E K p,
      SphericalHeckeAlgebra
          (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r
        →ₐ[ℂ] SphericalHeckeAlgebra (splitPlaceField w.1) r)
    (b₁ : SphericalHeckeAlgebra D.extension.field 0 →ₐ[ℂ]
      SphericalHeckeAlgebra (PadicField.rational p) 0)
    (x : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) : ℂ :=
  (∏ w : UpperPlace E K p, b w (List.ofFn (factorTestFunction D hsplit F w)).prod (x.1 w)) *
    b₁ (multiplierTestFunction D) x.2

/-- At a split chart the base change `f_j` of `φ_j`, in the coordinates
`Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)`, is the product of the unramified base changes of the
factor test functions: of degree `d_w` from `GL_{r+1}(L'_w)` to `GL_{r+1}(K_w)` for the product of
the factor test functions at `w`, and of degree `f j` from `GL_1(L)` to `GL_1(ℚ_p)` for the
multiplier test function. -/
theorem complexHeckeFunction_fj_eq_splitProductBaseChange (B : SphericalBaseChange hΦ D)
    (b : ∀ w : UpperPlace E K p,
      SphericalHeckeAlgebra
          (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r
        →ₐ[ℂ] SphericalHeckeAlgebra (splitPlaceField w.1) r)
    (hb : ∀ w : UpperPlace E K p, IsUnramifiedBaseChangeHom (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r (b w))
    (b₁ : SphericalHeckeAlgebra D.extension.field 0 →ₐ[ℂ]
      SphericalHeckeAlgebra (PadicField.rational p) 0)
    (hb₁ : IsUnramifiedBaseChangeHom (PadicField.rational p) D.extension.field
      (localDegree p θ nfun * j) 0 b₁)
    (x : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier) :
    complexHeckeFunction B.fj ((baseCoordinates c hsplit).symm x) =
      splitProductBaseChange D hsplit F b b₁ x := by
  classical
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution (BaseField p)
  have := baseProductHaar_isHaarMeasure (E := E) (K := K) (p := p) (r := r)
  let ψ := baseCoordinates c hsplit
  let h₁ := fun x => complexHeckeFunction B.fj (ψ.symm x)
  let h₂ := splitProductBaseChange D hsplit F b b₁
  have hlev : ∀ k, k ∈ splitBaseLevelSet E K p r → ψ.symm k ∈ c.level := by
    intro k hk
    rw [baseCoordinates_mem_level_iff D.geometric hsplit, ContinuousMulEquiv.apply_symm_apply]
    exact (mem_splitBaseLevelSet_iff E K p r k).mp hk
  -- invariance
  have h₁l : ∀ k ∈ splitBaseLevelSet E K p r, ∀ g, h₁ (k * g) = h₁ g := fun k hk g => by
    simp only [h₁, map_mul]
    exact complexHeckeFunction_mul_left B.fj (hlev k hk) _
  have h₁r : ∀ k ∈ splitBaseLevelSet E K p r, ∀ g, h₁ (g * k) = h₁ g := fun k hk g => by
    simp only [h₁, map_mul]
    exact complexHeckeFunction_mul_right B.fj _ (hlev k hk)
  have h₂l : ∀ k ∈ splitBaseLevelSet E K p r, ∀ g, h₂ (k * g) = h₂ g := fun k hk g => by
    rw [mem_splitBaseLevelSet_iff] at hk
    simp only [h₂, splitProductBaseChange, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    congr 1
    · exact Finset.prod_congr rfl fun w _ => sphericalHeckeFunction_mul_left _ (hk.1 w) _
    · exact sphericalHeckeFunction_mul_left _ hk.2 _
  have h₂r : ∀ k ∈ splitBaseLevelSet E K p r, ∀ g, h₂ (g * k) = h₂ g := fun k hk g => by
    rw [mem_splitBaseLevelSet_iff] at hk
    simp only [h₂, splitProductBaseChange, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    congr 1
    · exact Finset.prod_congr rfl fun w _ => sphericalHeckeFunction_mul_right _ _ (hk.1 w)
    · exact sphericalHeckeFunction_mul_right _ _ hk.2
  -- regularity
  have h₁c : Continuous h₁ :=
    (Langlands.RankinSelberg.isLocallyConstant_of_mul_right_invariant
      (isOpen_splitBaseLevelSet E K p r) (one_mem_splitBaseLevelSet E K p r)
      fun g k hk => h₁r k hk g).continuous
  have h₁s : HasCompactSupport h₁ := by
    refine hasCompactSupport_of_finite_translates (isCompact_splitBaseLevelSet E K p r)
      (B.fj.1.support.image fun q => ψ q.out) h₁ fun x hx => ?_
    let q : LocalPoints σ (rationalPrimePlace p) ⧸ c.level := (ψ.symm x : _)
    have hq : q ∈ B.fj.1.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply hx
      simp only [h₁, complexHeckeFunction]
      rw [show ((ψ.symm x : LocalPoints σ (rationalPrimePlace p)) :
        LocalPoints σ (rationalPrimePlace p) ⧸ c.level) = q from rfl, h0, Rat.cast_zero]
    refine ⟨ψ q.out, Finset.mem_image_of_mem _ hq, ?_⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul c.level (ψ.symm x)
    have hmem : ψ.symm (ψ q.out)⁻¹ * ψ.symm x ∈ c.level := by
      rw [map_inv, ContinuousMulEquiv.symm_apply_apply,
        show q.out = ψ.symm x * k from hk, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem k.2
    rw [mem_splitBaseLevelSet_iff]
    rw [← map_mul, baseCoordinates_mem_level_iff D.geometric hsplit,
      ContinuousMulEquiv.apply_symm_apply] at hmem
    exact hmem
  have h₂c : Continuous h₂ := by
    refine (continuous_finsetProd _ fun w _ => ?_).mul ?_
    · exact (continuous_sphericalHeckeFunction _).comp ((continuous_apply w).comp continuous_fst)
    · exact (continuous_sphericalHeckeFunction _).comp continuous_snd
  have h₂s : HasCompactSupport h₂ :=
    hasCompactSupport_prod_apply_mul
      (fun w g => b w (List.ofFn (factorTestFunction D hsplit F w)).prod g)
      (fun g => b₁ (multiplierTestFunction D) g)
      (fun w => hasCompactSupport_sphericalHeckeFunction _)
      (hasCompactSupport_sphericalHeckeFunction _)
  -- integrals
  have hint₂ : ∀ (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ),
      ∫ x, h₂ x * splitBaseSection r z z₁ x ∂(baseProductHaar p E K r) =
        (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
          ∫ g, factorTestFunction D hsplit F w s g *
            sphericalPrincipalSeriesSection _ (fun k => z w k ^ (F w).d) g ∂(sphericalHaar _ r)) *
          ∫ g, multiplierTestFunction D g * sphericalPrincipalSeriesSection D.extension.field
            (fun k => z₁ k ^ (localDegree p θ nfun * j)) g
            ∂(sphericalHaar D.extension.field 0) := by
    intro z z₁
    have h3 : ∀ x, h₂ x * splitBaseSection r z z₁ x =
        (fun u : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) =>
          ∏ w : UpperPlace E K p, b w (List.ofFn (factorTestFunction D hsplit F w)).prod (u w) *
            sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) (u w)) x.1 *
        (fun g : GeneralLinear 1 (PadicField.rational p).Carrier =>
          b₁ (multiplierTestFunction D) g *
            sphericalPrincipalSeriesSection (PadicField.rational p) z₁ g) x.2 := by
      intro x
      simp only [h₂, splitProductBaseChange, splitBaseSection, Finset.prod_mul_distrib]
      ring
    have hprod := integral_prod_mul (μ := Measure.pi fun w : UpperPlace E K p =>
        sphericalHaar (splitPlaceField w.1) r)
      (ν := sphericalHaar (PadicField.rational p) 0)
      (fun u : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) =>
        ∏ w : UpperPlace E K p, b w (List.ofFn (factorTestFunction D hsplit F w)).prod (u w) *
          sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) (u w))
      (fun g : GeneralLinear 1 (PadicField.rational p).Carrier =>
        b₁ (multiplierTestFunction D) g *
          sphericalPrincipalSeriesSection (PadicField.rational p) z₁ g)
    rw [integral_congr_ae (ae_of_all _ h3)]
    refine hprod.trans ?_
    refine congrArg₂ (· * ·) ((integral_fintype_prod_eq_prod (fun (w : UpperPlace E K p)
        (g : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) =>
        b w (List.ofFn (factorTestFunction D hsplit F w)).prod g *
          sphericalPrincipalSeriesSection (splitPlaceField w.1) (z w) g)).trans ?_) ?_
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [integral_baseChange_mul_section (hb w), integral_listProd_ofFn_mul_section]
    · exact integral_baseChange_mul_section hb₁ _ z₁
  have hint₁ : ∀ (z : UpperPlace E K p → Fin (r + 1) → ℂˣ) (z₁ : Fin 1 → ℂˣ),
      ∫ x, h₁ x * splitBaseSection r z z₁ x ∂(baseProductHaar p E K r) =
        (∏ w : UpperPlace E K p, ∏ s : Fin ((F w).m + 1),
          ∫ g, factorTestFunction D hsplit F w s g *
            sphericalPrincipalSeriesSection _ (fun k => z w k ^ (F w).d) g ∂(sphericalHaar _ r)) *
          ∫ g, multiplierTestFunction D g * sphericalPrincipalSeriesSection D.extension.field
            (fun k => z₁ k ^ (localDegree p θ nfun * j)) g
            ∂(sphericalHaar D.extension.field 0) := by
    intro z z₁
    rw [integral_fj_splitBaseSection hsplit B z z₁,
      ← sum_phi_splitExtensionWeight hΦ D hsplit F B.extensionIwasawa]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨t, u, ht, hu, hq⟩ :=
      (B.extensionIwasawa.exponent_spec q (B.extensionIwasawa.exponent q)).mp rfl
    beta_reduce
    rw [splitBaseWeight_normCochar hΦ D hsplit F ht z z₁]
  -- separation
  have hzero : h₁ - h₂ = 0 := by
    refine splitBase_sphericalSeparation E K p r (h₁ - h₂) (h₁c.sub h₂c) (h₁s.sub h₂s)
      (fun k hk g => by simp only [Pi.sub_apply, h₁l k hk g, h₂l k hk g])
      (fun k hk g => by simp only [Pi.sub_apply, h₁r k hk g, h₂r k hk g]) fun zz => ?_
    have hΦc : Continuous (splitBaseSection r zz.1 zz.2) :=
      (continuous_finsetProd _ fun w _ =>
        ((continuous_sphericalPrincipalSeriesSection _ r (zz.1 w)).comp
          ((continuous_apply w).comp continuous_fst))).mul
        ((continuous_sphericalPrincipalSeriesSection _ 0 zz.2).comp continuous_snd)
    have hi₁ : Integrable (fun x => h₁ x * splitBaseSection r zz.1 zz.2 x)
        (baseProductHaar p E K r) :=
      (h₁c.mul hΦc).integrable_of_hasCompactSupport h₁s.mul_right
    have hi₂ : Integrable (fun x => h₂ x * splitBaseSection r zz.1 zz.2 x)
        (baseProductHaar p E K r) :=
      (h₂c.mul hΦc).integrable_of_hasCompactSupport h₂s.mul_right
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub hi₁ hi₂, hint₁, hint₂, sub_self]
  exact sub_eq_zero.mp (congrFun hzero x)

end HeckeIdentification

end Langlands.Shimura.KottwitzLocal
