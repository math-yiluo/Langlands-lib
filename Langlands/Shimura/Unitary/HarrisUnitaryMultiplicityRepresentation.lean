import Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors
import Langlands.Shimura.Unitary.HarrisUnitaryEulerPoincareCohomology
import Langlands.Weil.Representation.OperationClosureProof
import Langlands.Representation.Category.FiniteIndexRestriction

/-!
# The multiplicity representation of the distinguished real factor

The image of a nonzero compact-factor intertwiner `T₀ : M^* → V` gives a finite-dimensional
type in the ambient Hilbert representation. Its Hilbert multiplicity space is a representation
of the factor at `d`. Evaluation identifies its finite vectors with `Hom_{K'}(M^*, V)`,
including the actions of `K₁` and the complexified Lie algebra of the factor.
See `HarrisUnitaryMultiplicityRepresentation.md`.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair ClozelRealPlace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The factor at `d` and the compact factors -/

section Groups

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

/-- Every element of the unitary group is `incl(a) c` with `c` in the compact factors. -/
theorem exists_harrisFactorInclusion_mul (g : (harrisArchimedeanInvolution n I d).unitary) :
    ∃ (a : (harrisArchimedeanInvolution n Unit ()).unitary) (c : harrisFactorComplement n d),
      g = harrisFactorInclusion n d a * c :=
  ⟨_, _, (harrisFactorInclusion_mul_complementPart g).symm⟩

/-- Every element of `K₀,∞` is `incl(a) c` with `a` in the compact group of the factor at `d`
and `c` in the compact factors. -/
theorem exists_harrisFactorInclusion_mul_of_mem :
    ∀ k ∈ harrisUnitaryK n I d, ∃ a ∈ harrisUnitaryK n Unit (), ∃ c ∈ harrisFactorComplement n d,
      k = harrisFactorInclusion n d a * c :=
  fun k hk => ⟨_, (harrisFactorKProjection n d ⟨k, hk⟩).2, _, (harrisFactorComplementPart n d k).2,
    (harrisFactorInclusion_mul_complementPart k).symm⟩

/-- The factor at `d` maps `K₁ = U(n - 1) × U(1)` into `K₀,∞`. -/
theorem harrisFactorInclusion_mem :
    ∀ a ∈ harrisUnitaryK n Unit (), harrisFactorInclusion n d a ∈ harrisUnitaryK n I d :=
  fun a ha => (harrisFactorKInclusion n d ⟨a, ha⟩).2

/-- The image of the factor at `d` commutes with the compact factors. -/
theorem harrisFactorInclusion_commute_complement
    (a : (harrisArchimedeanInvolution n Unit ()).unitary) (c : harrisFactorComplement n d) :
    harrisFactorInclusion n d a * c = c * harrisFactorInclusion n d a :=
  harrisFactorInclusion_commute a c.2

variable (n d) in
theorem continuous_harrisFactorInclusion : Continuous (harrisFactorInclusion (I := I) n d) := by
  refine continuous_induced_rng.2 (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact (continuous_mulSingle d).comp ((continuous_apply ()).comp
      (Units.continuous_val.comp continuous_subtype_val))
  · exact (continuous_mulSingle d).comp ((continuous_apply ()).comp
      (Units.continuous_coe_inv.comp continuous_subtype_val))

end Groups

/-! ## The image of an intertwiner from the dual of `M` -/

section Image

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (σ : (harrisArchimedeanInvolution n I d).unitary →* (E →L[ℂ] E))
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  (M : Subrepresentation (harrisFactorComplementRep ξK))

/-- The `K₀,∞`-finite vectors of a representation `σ` of the unitary group. -/
abbrev harrisUnitaryFinite := continuousFinite (σ.comp (harrisUnitaryK n I d).subtype)

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientPartRep_eq {k : harrisUnitaryK n I d} {c : harrisFactorComplement n d}
    (h : (k : (harrisArchimedeanInvolution n I d).unitary) = c) :
    harrisCoefficientPartRep M k = M.toRepresentation c := by
  change M.toRepresentation (harrisFactorComplementPart n d k) = M.toRepresentation c
  congr 1
  apply Subtype.ext
  rw [harrisFactorComplementPart_coe, h, MonoidHom.mem_ker.mp c.2, map_one, inv_one, one_mul]

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientPartRep_dual_eq {k : harrisUnitaryK n I d}
    {c : harrisFactorComplement n d}
    (h : (k : (harrisArchimedeanInvolution n I d).unitary) = c) :
    (harrisCoefficientPartRep M).dual k = M.toRepresentation.dual c := by
  rw [Representation.dual_apply, Representation.dual_apply,
    harrisCoefficientPartRep_eq M (k := k⁻¹) (c := c⁻¹) (by rw [InvMemClass.coe_inv,
      InvMemClass.coe_inv, h])]

variable {σ M}

/-- An intertwiner `T₀ : M^* → V` as a linear map into `E`. -/
def harrisCoefficientImageMap (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) :
    Module.Dual ℂ M.toSubmodule →ₗ[ℂ] E :=
  (harrisUnitaryFinite σ).toSubmodule.subtype ∘ₗ T₀.1

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientImageMap_dual
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)
    (c : harrisFactorComplement n d) (φ : Module.Dual ℂ M.toSubmodule) :
    harrisCoefficientImageMap T₀ (M.toRepresentation.dual c φ) = σ c (harrisCoefficientImageMap T₀ φ) := by
  let k : harrisUnitaryK n I d := ⟨c, harrisFactorComplement_le_harrisUnitaryK c.2⟩
  have hk : harrisFactorKProjection n d k = 1 := Subtype.ext (MonoidHom.mem_ker.mp c.2)
  have h := congrArg (fun f : Module.Dual ℂ M.toSubmodule →ₗ[ℂ]
    (harrisUnitaryFinite σ).toSubmodule => (f φ : E)) (T₀.2 k hk)
  simp only [LinearMap.comp_apply, harrisCoefficientPartRep_dual_eq M (k := k) (c := c) rfl] at h
  exact h

/-- The image `F = T₀(M^*)` of an intertwiner in `E`. -/
def harrisCoefficientImage (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) :
    Submodule ℂ E :=
  LinearMap.range (harrisCoefficientImageMap T₀)

instance harrisCoefficientImage.finiteDimensional
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) :
    FiniteDimensional ℂ (harrisCoefficientImage T₀) :=
  LinearMap.finiteDimensional_range _

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem mem_harrisCoefficientImage_iff
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) {v : E} :
    v ∈ harrisCoefficientImage T₀ ↔ ∃ φ, harrisCoefficientImageMap T₀ φ = v :=
  LinearMap.mem_range

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem harrisCoefficientImageMap_mem
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)
    (φ : Module.Dual ℂ M.toSubmodule) : harrisCoefficientImageMap T₀ φ ∈ harrisCoefficientImage T₀ :=
  LinearMap.mem_range_self _ φ

omit [Fintype I] [FiniteDimensional ℂ W] in
/-- The image `T₀(M^*)` is stable under the compact factors. -/
theorem harrisCoefficientImage_stable
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)
    (c : harrisFactorComplement n d) (v : E) (hv : v ∈ harrisCoefficientImage T₀) :
    σ c v ∈ harrisCoefficientImage T₀ := by
  obtain ⟨φ, rfl⟩ := (mem_harrisCoefficientImage_iff T₀).mp hv
  exact (mem_harrisCoefficientImage_iff T₀).mpr ⟨_, harrisCoefficientImageMap_dual T₀ c φ⟩

/-- The preimage in `M^*` of a subspace of `E` stable under the compact factors, as a
subrepresentation of the dual of `M`. -/
def harrisCoefficientImageComap
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) (S : Submodule ℂ E)
    (hS : ∀ (c : harrisFactorComplement n d) (v : E), v ∈ S → σ c v ∈ S) :
    Subrepresentation M.toRepresentation.dual where
  toSubmodule := S.comap (harrisCoefficientImageMap T₀)
  apply_mem_toSubmodule c φ hφ := by
    change harrisCoefficientImageMap T₀ (M.toRepresentation.dual c φ) ∈ S
    rw [harrisCoefficientImageMap_dual]
    exact hS c _ hφ

omit [Fintype I] in
variable (M) in
/-- The dual of an irreducible `M` is irreducible. -/
theorem isIrreducible_dual_of_isAtom (hM : IsAtom M) : M.toRepresentation.dual.IsIrreducible := by
  have := Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom M hM
  exact (Langlands.Weil.OperationClosure.irreducible_dual_iff _).mpr this

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem exists_harrisCoefficientImageMap_ne_zero
    {T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M} (hT₀ : T₀ ≠ 0) :
    ∃ φ, harrisCoefficientImageMap T₀ φ ≠ 0 := by
  by_contra h
  exact hT₀ (Subtype.ext (LinearMap.ext fun φ => Subtype.ext (not_not.mp fun h' => h ⟨φ, h'⟩)))

omit [Fintype I] in
/-- A nonzero intertwiner from the dual of an irreducible `M` is injective. -/
theorem harrisCoefficientImageMap_injective (hM : IsAtom M)
    {T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M} (hT₀ : T₀ ≠ 0) :
    Function.Injective (harrisCoefficientImageMap T₀) := by
  have := isIrreducible_dual_of_isAtom M hM
  rcases IsSimpleOrder.eq_bot_or_eq_top (harrisCoefficientImageComap T₀ ⊥ fun c v hv => by
      rw [Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]) with h | h
  · have hc : (⊥ : Submodule ℂ E).comap (harrisCoefficientImageMap T₀) = ⊥ :=
      congrArg Subrepresentation.toSubmodule h
    exact LinearMap.ker_eq_bot.mp hc
  · exfalso
    obtain ⟨φ, hφ⟩ := exists_harrisCoefficientImageMap_ne_zero hT₀
    have hc : (⊥ : Submodule ℂ E).comap (harrisCoefficientImageMap T₀) = ⊤ :=
      congrArg Subrepresentation.toSubmodule h
    have hmem : φ ∈ (⊥ : Submodule ℂ E).comap (harrisCoefficientImageMap T₀) := by
      rw [hc]
      exact Submodule.mem_top
    exact hφ ((Submodule.mem_bot ℂ).mp hmem)

omit [Fintype I] in
/-- The image `T₀(M^*)` has no subspace stable under the compact factors other than `0` and
itself, if `M` is irreducible. -/
theorem harrisCoefficientImage_irreducible (hM : IsAtom M)
    (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M) (S : Submodule ℂ E)
    (hle : S ≤ harrisCoefficientImage T₀)
    (hS : ∀ (c : harrisFactorComplement n d) (v : E), v ∈ S → σ c v ∈ S) :
    S = ⊥ ∨ S = harrisCoefficientImage T₀ := by
  have := isIrreducible_dual_of_isAtom M hM
  have hmap : (S.comap (harrisCoefficientImageMap T₀)).map (harrisCoefficientImageMap T₀) = S :=
    Submodule.map_comap_eq_of_le hle
  rcases IsSimpleOrder.eq_bot_or_eq_top (harrisCoefficientImageComap T₀ S hS) with h | h
  · left
    have hc : S.comap (harrisCoefficientImageMap T₀) = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [← hmap, hc, Submodule.map_bot]
  · right
    have hc : S.comap (harrisCoefficientImageMap T₀) = ⊤ := congrArg Subrepresentation.toSubmodule h
    rw [← hmap, hc, Submodule.map_top]
    rfl

end Image

/-! ## The multiplicity representation of the factor at `d` -/

section Multiplicity

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : (harrisArchimedeanInvolution n I d).unitary →* (E →L[ℂ] E)}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {M : Subrepresentation (harrisFactorComplementRep ξK)}
  (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)

/-- An orthonormal basis `(b_j)` of the image `F = T₀(M^*)`. -/
def harrisCoefficientImageBasis :
    OrthonormalBasis (Fin (Module.finrank ℂ (harrisCoefficientImage T₀))) ℂ
      (harrisCoefficientImage T₀) :=
  stdOrthonormalBasis ℂ (harrisCoefficientImage T₀)

/-- The matrix type `τ(c)_{ij} = ⟪b_i, σ(c) b_j⟫` of `F = T₀(M^*)` under the compact factors. -/
def harrisCoefficientImageType : harrisFactorComplement n d →*
    Matrix (Fin (Module.finrank ℂ (harrisCoefficientImage T₀)))
      (Fin (Module.finrank ℂ (harrisCoefficientImage T₀))) ℂ :=
  subspaceMatrixHom σ (harrisFactorComplement n d) (harrisCoefficientImageBasis T₀)
    (harrisCoefficientImage_stable T₀)

/-- The multiplicity space of the matrix type of `T₀(M^*)` in `σ`. -/
abbrev harrisMultiplicitySpace :=
  multiplicitySpace σ (harrisFactorComplement n d) (harrisCoefficientImageType T₀)

/-- The action of the factor `U(n - 1, 1)` at `d` on the multiplicity space. -/
abbrev harrisMultiplicityAction : (noncompactInvolution n).unitary →*
    (harrisMultiplicitySpace T₀ →L[ℂ] harrisMultiplicitySpace T₀) :=
  multiplicityAction σ (harrisFactorComplement n d) (harrisCoefficientImageType T₀)
    (harrisFactorInclusion n d) harrisFactorInclusion_commute_complement

/-- The `K₁`-finite vectors of the multiplicity space. -/
abbrev harrisMultiplicityFinite :=
  continuousFinite ((harrisMultiplicityAction T₀).comp (harrisUnitaryK n Unit ()).subtype)

variable (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitaryFinite σ).toSubmodule)
  (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I)
    (v : (harrisUnitaryFinite σ).toSubmodule),
    (harrisUnitaryFinite σ).toRepresentation k (πV X v) =
      πV ((harrisUnitaryPair n I d).ad k X) ((harrisUnitaryFinite σ).toRepresentation k v))

omit [Fintype I] in
include hρ in
/-- The Lie algebra of the factor at `d` commutes with the compact factors on the
`K₀,∞`-finite vectors. -/
theorem harrisFactorLie_commute (c : harrisFactorComplement n d) (Y : HarrisUnitaryLieAlgebra n Unit)
    (v w : (harrisUnitaryFinite σ).toSubmodule) (h : (w : E) = σ c v) :
    ((πV.comp (harrisFactorLieInclusion n d)) Y w : E) =
      σ c ((πV.comp (harrisFactorLieInclusion n d)) Y v : E) := by
  let k : harrisUnitaryK n I d := ⟨c, harrisFactorComplement_le_harrisUnitaryK c.2⟩
  have hw : w = (harrisUnitaryFinite σ).toRepresentation k v := Subtype.ext h
  have h1 := hρ k (harrisFactorLieInclusion n d Y) v
  have h2 : (harrisUnitaryPair n I d).ad k (harrisFactorLieInclusion n d Y) =
      harrisFactorLieInclusion n d Y :=
    harrisUnitaryAd_lieInclusion_of_mem_complement c.2 Y
  have h3 : πV (harrisFactorLieInclusion n d Y) ((harrisUnitaryFinite σ).toRepresentation k v) =
      (harrisUnitaryFinite σ).toRepresentation k (πV (harrisFactorLieInclusion n d Y) v) := by
    rw [h1, h2]
  subst hw
  exact congrArg Subtype.val h3

/-- The Lie algebra of the factor at `d` acting coordinatewise on the `K₁`-finite vectors of the
multiplicity space. -/
def harrisUnitaryMultiplicityLie : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆
    Module.End ℂ (harrisMultiplicityFinite T₀).toSubmodule :=
  multiplicityLieAction (τ := harrisCoefficientImageType T₀) exists_harrisFactorInclusion_mul_of_mem
    harrisFactorInclusion_mem (πV.comp (harrisFactorLieInclusion n d)) (harrisFactorLie_commute πV hρ)

omit [Fintype I] [FiniteDimensional ℂ W] in
theorem continuous_harrisFactorInclusion_apply (hσ : IsContinuousRepresentation σ) (v : E) :
    Continuous fun a : (harrisArchimedeanInvolution n Unit ()).unitary =>
      σ (harrisFactorInclusion n d a) v :=
  Continuous.comp (g := fun p : (harrisArchimedeanInvolution n I d).unitary × E => σ p.1 p.2) hσ
    ((continuous_harrisFactorInclusion n d).prodMk continuous_const)

omit [Fintype I] in
include hρ in
theorem harrisMultiplicity_ad (a : harrisUnitaryK n Unit ()) (Y : HarrisUnitaryLieAlgebra n Unit)
    (v w : (harrisUnitaryFinite σ).toSubmodule) (h : (w : E) = σ (harrisFactorInclusion n d a) v) :
    σ (harrisFactorInclusion n d a) ((πV.comp (harrisFactorLieInclusion n d)) Y v : E) =
      ((πV.comp (harrisFactorLieInclusion n d)) ((harrisUnitaryPair n Unit ()).ad a Y) w : E) := by
  let k := harrisFactorKInclusion (I := I) n d a
  have hw : w = (harrisUnitaryFinite σ).toRepresentation k v := Subtype.ext h
  have h1 := hρ k (harrisFactorLieInclusion n d Y) v
  have h2 := harrisFactorLieInclusion_ad n (I := I) d a Y
  have h3 : (harrisUnitaryFinite σ).toRepresentation k (πV (harrisFactorLieInclusion n d Y) v) =
      πV (harrisFactorLieInclusion n d ((harrisUnitaryPair n Unit ()).ad a Y))
        ((harrisUnitaryFinite σ).toRepresentation k v) := by
    rw [h1, h2]
  subst hw
  exact congrArg Subtype.val h3

variable [CompleteSpace E]

instance harrisMultiplicitySpace.completeSpace : CompleteSpace (harrisMultiplicitySpace T₀) :=
  (isClosed_multiplicitySpace σ _ _).completeSpace_coe

omit [Fintype I] [CompleteSpace E] in
variable {T₀} in
theorem nontrivial_harrisMultiplicitySpace (hT₀ : T₀ ≠ 0) :
    Nontrivial (harrisMultiplicitySpace T₀) := by
  obtain ⟨φ, hφ⟩ := exists_harrisCoefficientImageMap_ne_zero hT₀
  have hpos : 0 < Module.finrank ℂ (harrisCoefficientImage T₀) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, harrisCoefficientImageMap_mem T₀ φ⟩, fun h => hφ (congrArg Subtype.val h)⟩
  let b := harrisCoefficientImageBasis T₀
  have hx := mem_multiplicitySpace_of_intertwining b (harrisCoefficientImage_stable T₀)
    LinearMap.id fun _ _ _ => rfl
  refine ⟨⟨⟨_, hx⟩, 0, fun h => ?_⟩⟩
  have h0 : ((b ⟨0, hpos⟩ : harrisCoefficientImage T₀) : E) = 0 := by
    have := congrArg (fun x : harrisMultiplicitySpace T₀ =>
      (x : PiLp 2 (fun _ : Fin (Module.finrank ℂ (harrisCoefficientImage T₀)) => E)) ⟨0, hpos⟩) h
    simpa using this
  exact b.orthonormal.ne_zero ⟨0, hpos⟩ (Submodule.coe_eq_zero.mp h0)

/-- **The multiplicity representation.** For a continuous unitary topologically irreducible
representation `σ` of the unitary group on a Hilbert space `E`, with a Lie action `πV` on the
`K₀,∞`-finite vectors forming a `(𝔤, K₀,∞)`-module and differentiating the orbit maps, and a
nonzero intertwiner `T₀ : M^* → V` from the dual of an irreducible `M`: the multiplicity space of
the matrix type of `T₀(M^*)` in `σ`, a unitary irreducible representation of the factor
`U(n - 1, 1)` at `d`. -/
def harrisUnitaryMultiplicityRepresentation (hσ : IsContinuousRepresentation σ)
    (hu : ∀ (g : (harrisArchimedeanInvolution n I d).unitary) (v w : E),
      ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ) (hM : IsAtom M) (hT₀ : T₀ ≠ 0)
    (hd : ∀ (c : ℝ → (harrisArchimedeanInvolution n I d).unitary) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c X → ∀ v : (harrisUnitaryFinite σ).toSubmodule,
        HasDerivAt (fun t => σ (c t) (v : E)) (πV X v : E) 0) :
    NoncompactRepresentation n where
  Space := harrisMultiplicitySpace T₀
  action := harrisMultiplicityAction T₀
  continuous_action := isContinuousRepresentation_multiplicityAction _ _ _ _ _ hσ
    (continuous_harrisFactorInclusion n d)
  unitary := inner_multiplicityAction _ _ _ _ _ fun _ => hu _
  irreducible := by
    have := nontrivial_harrisMultiplicitySpace hT₀
    exact isTopologicallyIrreducible_multiplicityAction _ _ _ _ _ (fun k => hu k) hirr
      (subspaceMatrixHom_mem_unitaryGroup _ _ fun k => hu k)
      (subspaceMatrixHom_irreducible _ _ (harrisCoefficientImage_irreducible hM T₀))
      exists_harrisFactorInclusion_mul
  lie := harrisUnitaryMultiplicityLie T₀ πV hρ
  isGKModule := isGKModule_multiplicityFinite _ _ _ _ (harrisUnitaryPair n Unit ())
    (continuous_harrisFactorInclusion_apply hσ)
    (fun γ _ hγ v => hd _ _
      (isHarrisUnitaryTangent_inclusion (γ := fun t => (γ t : (noncompactInvolution n).unitary)) hγ) v)
    (harrisMultiplicity_ad πV hρ)
  differentiates c X hc x := hasDerivAt_multiplicityAction _ _ _ _ c X
    (fun v => hd _ _ (isHarrisUnitaryTangent_inclusion hc) v) x

end Multiplicity

/-! ## The multiplicity space and the intertwiners from the dual of `M` -/

section Intertwiners

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : (harrisArchimedeanInvolution n I d).unitary →* (E →L[ℂ] E)}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ξK : Representation ℂ (harrisArchimedeanInvolution n I d).unitary W}
  {M : Subrepresentation (harrisFactorComplementRep ξK)}
  (T₀ : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M)

/-- The `j`-th coordinate of a `K₁`-finite vector of the multiplicity space, a `K₀,∞`-finite
vector of `E`. -/
abbrev harrisMultiplicityCoord (j : Fin (Module.finrank ℂ (harrisCoefficientImage T₀))) :
    (harrisMultiplicityFinite T₀).toSubmodule →ₗ[ℂ] (harrisUnitaryFinite σ).toSubmodule :=
  finiteCoord (τ := harrisCoefficientImageType T₀) exists_harrisFactorInclusion_mul_of_mem j

/-- For a `K₁`-finite vector `x` of the multiplicity space, the linear map
`φ ↦ ∑_j ⟪b_j, T₀ φ⟫ x_j` from `M^*` to the `K₀,∞`-finite vectors. -/
def harrisMultiplicityEvalMap (x : (harrisMultiplicityFinite T₀).toSubmodule) :
    Module.Dual ℂ M.toSubmodule →ₗ[ℂ] (harrisUnitaryFinite σ).toSubmodule where
  toFun φ := ∑ j, ⟪(harrisCoefficientImageBasis T₀ j : E), harrisCoefficientImageMap T₀ φ⟫_ℂ •
    harrisMultiplicityCoord T₀ j x
  map_add' φ ψ := by
    simp only [map_add, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [map_smul, inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype I] in
theorem harrisMultiplicityEvalMap_coe (x : (harrisMultiplicityFinite T₀).toSubmodule)
    (φ : Module.Dual ℂ M.toSubmodule) :
    (harrisMultiplicityEvalMap T₀ x φ : E) =
      subspaceEval (harrisCoefficientImageBasis T₀)
        ((x : harrisMultiplicitySpace T₀) :
          PiLp 2 (fun _ : Fin (Module.finrank ℂ (harrisCoefficientImage T₀)) => E))
        (harrisCoefficientImageMap T₀ φ) := by
  simp only [harrisMultiplicityEvalMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
    Submodule.coe_smul, subspaceEval_apply]
  rfl

omit [Fintype I] in
theorem harrisMultiplicityEvalMap_mem (x : (harrisMultiplicityFinite T₀).toSubmodule) :
    harrisMultiplicityEvalMap T₀ x ∈ harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M := by
  intro k hk
  have hc := harrisFactorKProjection_eq_one_iff.mp hk
  refine LinearMap.ext fun φ => Subtype.ext ?_
  have h1 : harrisCoefficientImageMap T₀ ((harrisCoefficientPartRep M).dual k φ) =
      σ k (harrisCoefficientImageMap T₀ φ) := by
    rw [harrisCoefficientPartRep_dual_eq M (k := k) (c := ⟨k, hc⟩) rfl]
    exact harrisCoefficientImageMap_dual T₀ ⟨k, hc⟩ φ
  change (harrisMultiplicityEvalMap T₀ x ((harrisCoefficientPartRep M).dual k φ) : E) =
    σ k (harrisMultiplicityEvalMap T₀ x φ : E)
  rw [harrisMultiplicityEvalMap_coe, harrisMultiplicityEvalMap_coe, h1]
  exact subspaceEval_apply_action (harrisCoefficientImageBasis T₀)
    (harrisCoefficientImage_stable T₀) (x : harrisMultiplicitySpace T₀).2 ⟨k, hc⟩
    (harrisCoefficientImageMap_mem T₀ φ)

/-- **The intertwiner `x ↦ (φ ↦ ∑_j ⟪b_j, T₀ φ⟫ x_j)`** from the `K₁`-finite vectors of the
multiplicity space to the intertwiners `M^* → V` for the compact factors. -/
def harrisUnitaryMultiplicityEval :
    (harrisMultiplicityFinite T₀).toSubmodule →ₗ[ℂ]
      harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M where
  toFun x := ⟨harrisMultiplicityEvalMap T₀ x, harrisMultiplicityEvalMap_mem T₀ x⟩
  map_add' x y := by
    refine Subtype.ext (LinearMap.ext fun φ => ?_)
    simp only [Submodule.coe_add, LinearMap.add_apply, harrisMultiplicityEvalMap, LinearMap.coe_mk,
      AddHom.coe_mk, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    refine Subtype.ext (LinearMap.ext fun φ => ?_)
    simp only [Submodule.coe_smul, LinearMap.smul_apply, harrisMultiplicityEvalMap,
      LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [Fintype I] in
theorem harrisMultiplicityEval_apply_coe (x : (harrisMultiplicityFinite T₀).toSubmodule) :
    (harrisUnitaryMultiplicityEval T₀ x : Module.Dual ℂ M.toSubmodule →ₗ[ℂ]
      (harrisUnitaryFinite σ).toSubmodule) = harrisMultiplicityEvalMap T₀ x :=
  rfl

variable (πV : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ (harrisUnitaryFinite σ).toSubmodule)
  (hρ : ∀ (k : harrisUnitaryK n I d) (X : HarrisUnitaryLieAlgebra n I)
    (v : (harrisUnitaryFinite σ).toSubmodule),
    (harrisUnitaryFinite σ).toRepresentation k (πV X v) =
      πV ((harrisUnitaryPair n I d).ad k X) ((harrisUnitaryFinite σ).toRepresentation k v))

omit [Fintype I] in
/-- The evaluation intertwines the actions of `K₁` and of the Lie algebra of the factor at `d`. -/
theorem harrisMultiplicityEval_mem :
    harrisUnitaryMultiplicityEval T₀ ∈ coefficientIntertwiners
      (harrisMultiplicityFinite T₀).toRepresentation (harrisUnitaryMultiplicityLie T₀ πV hρ)
      (harrisCoefficientHomK (harrisUnitaryFinite σ).toRepresentation M)
      (harrisCoefficientHomLie M hρ) := by
  refine mem_coefficientIntertwiners.mpr ⟨fun h x => ?_, fun Y x => ?_⟩
  · refine Subtype.ext (LinearMap.ext fun φ => Subtype.ext ?_)
    change (harrisMultiplicityEvalMap T₀ _ φ : E) =
      σ (harrisFactorInclusion n d h) (harrisMultiplicityEvalMap T₀ x φ : E)
    simp only [harrisMultiplicityEvalMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
      Submodule.coe_smul, map_sum, map_smul]
    rfl
  · refine Subtype.ext (LinearMap.ext fun φ => ?_)
    change harrisMultiplicityEvalMap T₀ (harrisUnitaryMultiplicityLie T₀ πV hρ Y x) φ =
      πV (harrisFactorLieInclusion n d Y) (harrisMultiplicityEvalMap T₀ x φ)
    simp only [harrisMultiplicityEvalMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    rfl

omit [Fintype I] in
theorem harrisMultiplicityEval_injective : Function.Injective (harrisUnitaryMultiplicityEval T₀) := by
  intro x y heq
  refine Subtype.ext (Subtype.ext (PiLp.ext fun j => ?_))
  obtain ⟨φ, hφ⟩ := (mem_harrisCoefficientImage_iff T₀).mp (harrisCoefficientImageBasis T₀ j).2
  have h :
      (harrisMultiplicityEvalMap T₀ x φ : E) = (harrisMultiplicityEvalMap T₀ y φ : E) :=
    congrArg (fun S : harrisCoefficientHom (harrisUnitaryFinite σ).toRepresentation M =>
      (S.1 φ : E)) heq
  simpa only [harrisMultiplicityEvalMap_coe, hφ, subspaceEval_basis] using h

omit [Fintype I] in
theorem harrisMultiplicityEval_surjective (hM : IsAtom M) (hT₀ : T₀ ≠ 0) :
    Function.Surjective (harrisUnitaryMultiplicityEval T₀) := by
  intro S
  have hinj := harrisCoefficientImageMap_injective hM hT₀
  let b := harrisCoefficientImageBasis T₀
  choose ψ hψ using fun j => (mem_harrisCoefficientImage_iff T₀).mp (b j).2
  let S' : Module.Dual ℂ M.toSubmodule →ₗ[ℂ] (harrisUnitaryFinite σ).toSubmodule := S
  have hx : (WithLp.toLp 2 fun j => (S' (ψ j) : E) :
      PiLp 2 (fun _ : Fin (Module.finrank ℂ (harrisCoefficientImage T₀)) => E)) ∈
      harrisMultiplicitySpace T₀ := by
    intro c j
    let k : harrisUnitaryK n I d := ⟨c, harrisFactorComplement_le_harrisUnitaryK c.2⟩
    have hk : harrisFactorKProjection n d k = 1 := harrisFactorKProjection_eq_one_iff.mpr c.2
    have hS := congrArg (fun T : Module.Dual ℂ M.toSubmodule →ₗ[ℂ]
      (harrisUnitaryFinite σ).toSubmodule => (T (ψ j) : E)) (S.2 k hk)
    have hdual : (harrisCoefficientPartRep M).dual k (ψ j) =
        ∑ i, harrisCoefficientImageType T₀ c i j • ψ i := by
      apply hinj
      rw [harrisCoefficientPartRep_dual_eq M (k := k) (c := c) rfl, harrisCoefficientImageMap_dual,
        hψ, map_sum]
      simp only [map_smul, hψ]
      exact apply_basis_eq_sum_hom b (harrisCoefficientImage_stable T₀) c j
    simp only [LinearMap.comp_apply, hdual, map_sum, map_smul] at hS
    change σ c (S' (ψ j) : E) = ∑ i, harrisCoefficientImageType T₀ c i j • (S' (ψ i) : E)
    refine hS.symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    rfl
  let x : (harrisMultiplicityFinite T₀).toSubmodule :=
    ⟨⟨_, hx⟩, mem_continuousFinite_of_coord harrisFactorInclusion_mem fun i => (S' (ψ i)).2⟩
  refine ⟨x, Subtype.ext (LinearMap.ext fun φ => ?_)⟩
  have hφ : ∑ i, ⟪(b i : E), harrisCoefficientImageMap T₀ φ⟫_ℂ • ψ i = φ := by
    apply hinj
    rw [map_sum]
    simp only [map_smul, hψ]
    exact (eq_sum_inner_smul_of_mem b (harrisCoefficientImageMap_mem T₀ φ)).symm
  change ∑ i, ⟪(b i : E), harrisCoefficientImageMap T₀ φ⟫_ℂ • harrisMultiplicityCoord T₀ i x = S' φ
  conv_rhs => rw [← hφ]
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- The evaluation as an intertwiner of `(𝔤𝔩_n(ℂ), K₁)`-modules. -/
def harrisMultiplicityIntertwiner :
    coefficientIntertwiners (harrisMultiplicityFinite T₀).toRepresentation
      (harrisUnitaryMultiplicityLie T₀ πV hρ)
      (harrisCoefficientHomK (harrisUnitaryFinite σ).toRepresentation M)
      (harrisCoefficientHomLie M hρ) :=
  ⟨harrisUnitaryMultiplicityEval T₀, harrisMultiplicityEval_mem T₀ πV hρ⟩

variable [CompleteSpace E]

/-- **Nonzero cohomology from the multiplicity representation.** Let `σ` be a continuous unitary
topologically irreducible representation of `U(n - 1, 1) × ∏_{i ≠ d} U(n)` on a Hilbert space
`E`, whose `K₀,∞`-finite vectors `V` form a `(𝔤, K₀,∞)`-module under a Lie action `πV`
differentiating the orbit maps. Let `M` be an irreducible representation of the compact factors
in `W`, `T₀ : M^* → V` a nonzero intertwiner, and `P` the multiplicity representation of the
factor at `d`. If `tr P(f) = t ≠ 0` for a test pair `(φ, f)` of the multiplicity space `S` of
`M` in `W`, then `H^i(𝔤, K₀,∞; V ⊗ W) ≠ 0` for some `i ≤ 2(n - 1)`. -/
theorem exists_nontrivial_harrisUnitaryTensorCohomology_of_multiplicityTrace
    (hσ : IsContinuousRepresentation σ)
    (hu : ∀ (g : (harrisArchimedeanInvolution n I d).unitary) (v w : E),
      ⟪σ g v, σ g w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hirr : IsTopologicallyIrreducible σ)
    (hGK : (harrisUnitaryPair n I d).IsGKModule (harrisUnitaryFinite σ).toRepresentation πV)
    (hd : ∀ (c : ℝ → (harrisArchimedeanInvolution n I d).unitary) (X : HarrisUnitaryLieAlgebra n I),
      IsHarrisUnitaryTangent c X → ∀ v : (harrisUnitaryFinite σ).toSubmodule,
        HasDerivAt (fun t => σ (c t) (v : E)) (πV X v : E) 0)
    {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W} (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (hirrξ : IsIrreducibleLieRepresentation ξ) (hM : IsAtom M) (hT₀ : T₀ ≠ 0)
    {κ : Fin n → ℤ} {μG : Measure (ComplexGroup n)} {μU : Measure (noncompactInvolution n).unitary}
    {φ : ComplexGroup n → ℂ} {f : (noncompactInvolution n).unitary → ℂ}
    (hpair : IsNoncompactPlaceTestPair κ (harrisFactorMultiplicityK M)
      (harrisFactorMultiplicityLie M hξ) μG μU φ f)
    {t : ℂ} (ht : HasTrace (harrisMultiplicityAction T₀) μU f 1 t) (ht0 : t ≠ 0) :
    ∃ i ≤ 2 * (n - 1), Nontrivial
      (harrisUnitaryTensorCohomology (harrisUnitaryFinite σ).toRepresentation πV ξK ξ i) := by
  let P : NoncompactRepresentation n :=
    harrisUnitaryMultiplicityRepresentation T₀ πV hGK.2.2.2 hσ hu hirr hM hT₀ hd
  let e := harrisMultiplicityIntertwiner T₀ πV hGK.2.2.2
  have he : Function.Bijective e.1 :=
    ⟨harrisMultiplicityEval_injective T₀, harrisMultiplicityEval_surjective T₀ hM hT₀⟩
  have htP : HasTrace P.action μU f 1 t := ht
  exact exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace
    (n := n) (I := I) (d := d) (ρ := (harrisUnitaryFinite σ).toRepresentation) (π := πV)
    (ξK := ξK) (ξ := ξ) hGK hξ hirrξ M hM
    (κ := κ) (μG := μG) (μU := μU) (φ := φ) (f := f) hpair P e he (t := t) htP ht0

end Intertwiners

end Langlands.Shimura
