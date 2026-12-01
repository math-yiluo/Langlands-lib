import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs
import Langlands.Galois.CoefficientIdentification
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # Kottwitz's power-trace identity from the case of nonzero fixed vectors

Kottwitz (1992) defines the integer `a(π_f)` and proves (5.5) for an irreducible admissible
`π_f` with nonzero vectors fixed by his level `K`. The proposition
`CMHarrisKottwitzFixedVectorPowerTraceStatement` is the power-trace identity (5.5) on the Harris
CM tower at level `U` for such `π_f`: the auxiliary clause and the identity at the places of
the unramified charts with Kottwitz's polynomial. The theorem
`cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` derives the published
`CMHarrisKottwitzPowerTraceIdentityStatement` from it. When `π_f` has no nonzero `U`-fixed
vector, the Hecke multiplicity spaces vanish and `a = 0` works. Otherwise the spherical support
of §6 follows from the nonzero fixed vectors, the hyperspecial chart level and the
irreducibility of `π_f` over `K̄`, without purity. See
`HarrisTaylorCMKottwitzPowerTraceReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzPolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-! ## Tensor products and extension of scalars -/

section Tensor

variable {k : Type*} [Field k] {G Gp : Type*} [Group G] [Group Gp]
  {Vp Va : Type*} [AddCommGroup Vp] [Module k Vp] [AddCommGroup Va] [Module k Va]

/-- The coordinate `x ⊗ y ↦ b^*_i(y) x` of `Vp ⊗ Va` along the `i`-th vector of a basis `b`
of `Va`. -/
private def rightCoordinate {ι : Type*} (b : Module.Basis ι k Va) (i : ι) :
    Vp ⊗[k] Va →ₗ[k] Vp :=
  TensorProduct.rid k Vp ∘ₗ (b.coord i).lTensor Vp

private theorem rightCoordinate_tmul {ι : Type*} (b : Module.Basis ι k Va) (i : ι)
    (x : Vp) (y : Va) : rightCoordinate b i (x ⊗ₜ y) = b.coord i y • x := by
  simp [rightCoordinate]

/-- The coordinates commute with endomorphisms of the left factor. -/
private theorem rightCoordinate_map {ι : Type*} (b : Module.Basis ι k Va) (i : ι)
    (f : Vp →ₗ[k] Vp) (t : Vp ⊗[k] Va) :
    rightCoordinate b i (TensorProduct.map f LinearMap.id t) = f (rightCoordinate b i t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [rightCoordinate_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A vector of `Vp ⊗ Va` with vanishing coordinates is zero. -/
private theorem eq_zero_of_rightCoordinate {ι : Type*} (b : Module.Basis ι k Va)
    (t : Vp ⊗[k] Va) (h : ∀ i, rightCoordinate b i t = 0) : t = 0 := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, map_zero, Finsupp.zero_apply]
  exact h i

/-- Let `G` act on `Vp` through `φ : G → Gp` and on `Va` by `ρa`. If `Vp ⊗ Va` has a nonzero
vector fixed by `H` and every element of the subgroup `Kp` of `Gp` is `φ g` for some `g ∈ H`
acting trivially on `Va`, then `Vp` has a nonzero `Kp`-fixed vector. -/
theorem fixedVectors_ne_bot_of_tprod (ρp : Representation k Gp Vp) (φ : G →* Gp)
    (ρa : Representation k G Va) (H : Subgroup G) (Kp : Subgroup Gp)
    (hK : ∀ x ∈ Kp, ∃ g ∈ H, φ g = x ∧ ρa g = 1)
    (h : fixedVectors (Representation.tprod (ρp.comp φ) ρa) H ≠ ⊥) :
    fixedVectors ρp Kp ≠ ⊥ := by
  obtain ⟨t, ht, hne⟩ := (Submodule.ne_bot_iff _).1 h
  let b := Module.Free.chooseBasis k Va
  intro hbot
  apply hne
  refine eq_zero_of_rightCoordinate b t fun i => ?_
  have hmem : rightCoordinate b i t ∈ fixedVectors ρp Kp := by
    refine (Representation.mem_invariants _ _).2 fun x => ?_
    obtain ⟨g, hg, hgx, hga⟩ := hK x.1 x.2
    have htg : Representation.tprod (ρp.comp φ) ρa g t = t :=
      (Representation.mem_invariants _ _).1 ht ⟨g, hg⟩
    rw [Representation.tprod_apply, hga, MonoidHom.comp_apply, hgx, Module.End.one_eq_id] at htg
    change ρp x.1 (rightCoordinate b i t) = rightCoordinate b i t
    rw [← rightCoordinate_map, htg]
  rw [hbot] at hmem
  exact (Submodule.mem_bot k).1 hmem

/-- Let `G` act on `Vp` through `φ : G → Gp` and on `Va` by `ρa`. If the extension of scalars
to `Ω` of the representation of `G` on `Vp ⊗ Va` is irreducible, so is the extension of scalars
of the representation of `Gp` on `Vp`. -/
theorem isIrreducible_baseChange_of_tprod {Ω : Type*} [Field Ω] [Algebra k Ω]
    (ρp : Representation k Gp Vp) (φ : G →* Gp) (ρa : Representation k G Va)
    (h : Representation.IsIrreducible
      ((Module.End.baseChangeHom k Ω (Vp ⊗[k] Va)).toMonoidHom.comp
        (Representation.tprod (ρp.comp φ) ρa))) :
    Representation.IsIrreducible ((Module.End.baseChangeHom k Ω Vp).toMonoidHom.comp ρp) := by
  classical
  have := h
  set σp := (Module.End.baseChangeHom k Ω Vp).toMonoidHom.comp ρp with hσp
  set σ := (Module.End.baseChangeHom k Ω (Vp ⊗[k] Va)).toMonoidHom.comp
    (Representation.tprod (ρp.comp φ) ρa) with hσ
  let r : Va → Vp →ₗ[k] Vp ⊗[k] Va := fun y => (TensorProduct.mk k Vp Va).flip y
  let Φ : Submodule Ω (Ω ⊗[k] Vp) → Submodule Ω (Ω ⊗[k] (Vp ⊗[k] Va)) :=
    fun W => ⨆ y, W.map ((r y).baseChange Ω)
  have hcomm (g : G) (y : Va) :
      σ g ∘ₗ (r y).baseChange Ω = (r (ρa g y)).baseChange Ω ∘ₗ σp (φ g) := by
    have h1 : Representation.tprod (ρp.comp φ) ρa g ∘ₗ r y = r (ρa g y) ∘ₗ ρp (φ g) := by
      ext x
      simp [r, Representation.tprod_apply]
    change (Representation.tprod (ρp.comp φ) ρa g).baseChange Ω ∘ₗ (r y).baseChange Ω =
      (r (ρa g y)).baseChange Ω ∘ₗ (ρp (φ g)).baseChange Ω
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h1]
  have hstab (W : Submodule Ω (Ω ⊗[k] Vp)) (hW : ∀ (x : Gp) ⦃w⦄, w ∈ W → σp x w ∈ W)
      (g : G) : Φ W ≤ (Φ W).comap (σ g) := by
    refine iSup_le fun y => ?_
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, hcomm, Submodule.map_comp]
    refine le_trans (Submodule.map_mono ?_)
      (le_iSup (fun y => W.map ((r y).baseChange Ω)) (ρa g y))
    rw [Submodule.map_le_iff_le_comap]
    exact fun w hw => hW (φ g) hw
  let Ψ : Subrepresentation σp → Subrepresentation σ := fun W =>
    ⟨Φ W.toSubmodule, fun g _ hv => hstab W.toSubmodule W.apply_mem_toSubmodule g hv⟩
  have hΨbot : Ψ ⊥ = ⊥ := by
    apply Subrepresentation.ext
    change (⨆ y, (⊥ : Submodule Ω (Ω ⊗[k] Vp)).map ((r y).baseChange Ω)) = ⊥
    simp only [Submodule.map_bot, iSup_bot]
  have hΨtop : Ψ ⊤ = ⊤ := by
    apply Subrepresentation.ext
    change (⨆ y, (⊤ : Submodule Ω (Ω ⊗[k] Vp)).map ((r y).baseChange Ω)) = ⊤
    rw [_root_.eq_top_iff]
    rintro t -
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => exact add_mem hs ht
    | tmul a s =>
      induction s using TensorProduct.inductionOn with
      | add s s' hs hs' => rw [TensorProduct.tmul_add]; exact add_mem hs hs'
      | tmul x y =>
        refine Submodule.mem_iSup_of_mem y ⟨a ⊗ₜ x, Submodule.mem_top, ?_⟩
        rfl
  have hVa : Nontrivial Va := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    exact Subrepresentation.ext (Subsingleton.elim _ _)
  let b := Module.Free.chooseBasis k Va
  let i₀ : Module.Free.ChooseBasisIndex k Va := Classical.choice b.index_nonempty
  let c : Vp ⊗[k] Va →ₗ[k] Vp := rightCoordinate b i₀
  have hcr (y : Va) : c.baseChange Ω ∘ₗ (r y).baseChange Ω = b.coord i₀ y • LinearMap.id := by
    rw [← LinearMap.baseChange_comp, show c ∘ₗ r y = b.coord i₀ y • LinearMap.id from
      LinearMap.ext fun x => rightCoordinate_tmul b i₀ x y, LinearMap.baseChange_smul,
      LinearMap.baseChange_id]
  have hret (w : Ω ⊗[k] Vp) : c.baseChange Ω ((r (b i₀)).baseChange Ω w) = w := by
    have h2 := LinearMap.congr_fun (hcr (b i₀)) w
    rw [LinearMap.comp_apply] at h2
    rw [h2]
    simp [b]
  have hle (W : Submodule Ω (Ω ⊗[k] Vp)) : (Φ W).map (c.baseChange Ω) ≤ W := by
    rw [Submodule.map_iSup]
    refine iSup_le fun y => ?_
    rw [← Submodule.map_comp, hcr]
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.smul_of_tower_mem W _ hw
  have hmemΦ (W : Submodule Ω (Ω ⊗[k] Vp)) {w : Ω ⊗[k] Vp} (hw : w ∈ W) :
      (r (b i₀)).baseChange Ω w ∈ Φ W :=
    Submodule.mem_iSup_of_mem (b i₀) (Submodule.mem_map_of_mem hw)
  have hnt : Nontrivial (Subrepresentation σp) := by
    refine ⟨⊥, ⊤, fun hbt => ?_⟩
    apply (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    rw [← hΨbot, ← hΨtop, hbt]
  refine { toNontrivial := hnt, eq_bot_or_eq_top := fun W => ?_ }
  rcases h.eq_bot_or_eq_top (Ψ W) with hW | hW
  · left
    refine Subrepresentation.ext (eq_bot_iff.2 fun w hw => ?_)
    have h3 : (r (b i₀)).baseChange Ω w ∈ (Ψ W).toSubmodule := hmemΦ _ hw
    rw [hW] at h3
    have h4 : (r (b i₀)).baseChange Ω w = 0 := h3
    rw [Submodule.mem_bot, ← hret w, h4, map_zero]
  · right
    refine Subrepresentation.ext (_root_.eq_top_iff.2 fun w _ => ?_)
    have h3 : (r (b i₀)).baseChange Ω w ∈ (Ψ W).toSubmodule := by
      rw [hW]
      exact Submodule.mem_top
    exact hle W.toSubmodule ⟨_, h3, hret w⟩

/-- Fixed vectors commute with extension of scalars: if `ρ` has no nonzero `H`-fixed vector,
neither has its extension of scalars to `Ω`. In a basis of `Ω` over `k`, the coefficients of
an `H`-fixed vector of `Ω ⊗[k] V` are `H`-fixed. -/
theorem fixedVectors_baseChange_eq_bot {Ω : Type*} [Field Ω] [Algebra k Ω]
    (ρ : Representation k G Vp) (H : Subgroup G) (hρ : fixedVectors ρ H = ⊥) :
    fixedVectors ((Module.End.baseChangeHom k Ω Vp).toMonoidHom.comp ρ) H = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun t ht => ?_
  let b := Module.Free.chooseBasis k Ω
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := Vp) b
  have hcoeff : ∀ (g : G) (s : Ω ⊗[k] Vp) (i : Module.Free.ChooseBasisIndex k Ω),
      e ((ρ g).baseChange Ω s) i = ρ g (e s i) := by
    intro g s i
    induction s using TensorProduct.inductionOn with
    | tmul m x =>
      rw [LinearMap.baseChange_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add s s' hs hs' => simp only [map_add, Finsupp.add_apply, hs, hs']
  have hfix (i : Module.Free.ChooseBasisIndex k Ω) : e t i ∈ fixedVectors ρ H := by
    refine (Representation.mem_invariants _ _).2 fun g => ?_
    have htg : (ρ g).baseChange Ω t = t := (Representation.mem_invariants _ _).1 ht g
    change ρ g (e t i) = e t i
    rw [← hcoeff, htg]
  apply e.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  have hi := hfix i
  rw [hρ] at hi
  exact (Submodule.mem_bot k).1 hi

end Tensor

/-! ## The local map at a prime -/

/-- The prime `p` lies in the prime ideal of a single finite place of `ℚ`, so the local map
from the points at the places dividing `p` to the points at `p` is bijective. -/
theorem dividingLocalMap_rationalPrimePlace_bijective {A : Type*} [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A) (p : ℕ) [Fact p.Prime] :
    Function.Bijective
      (σ.dividingLocalMap p ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩) := by
  classical
  let v : {v : Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal} :=
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩
  have hv (w : {v : Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal}) : w = v :=
    Subtype.ext (eq_rationalPrimePlace p w.2)
  let ev := Pi.evalAlgHom ℚ (fun w : {v : Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal} ↦
    FiniteCompletion ℚ w.1) v
  have hbij : Function.Bijective ev := by
    refine ⟨fun a b hab => funext fun w => ?_, fun x => ⟨Pi.single v x, by simp [ev]⟩⟩
    obtain rfl := hv w
    exact hab
  exact (σ.pointsEquiv (AlgEquiv.ofBijective ev hbij)).bijective

/-! ## The Harris CM tower at level `U` -/

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

/-! ## The spherical support of §6 from nonzero fixed vectors -/

omit [IsCMField F] [IsScalarTower E F A] [NumberField K] in
/-- Kottwitz (1992), §6, spherical support, from nonzero fixed vectors: let `π_f` be
irreducible over `K̄` with a nonzero vector fixed by the level of `U`, and let `π_f` be
`π_{p₀} ⊗ π^{p₀}`. If the level of `U` is `K_{p₀} × K^{p₀}` for the level `K_{p₀}` of a
standard unramified chart at `p₀`, then `π_{p₀}` is irreducible over `K̄` and has a nonzero
`K_{p₀}`-fixed vector, so it is spherical. No purity is used. -/
theorem isSphericalIrreducible_of_fixedVectors_ne_bot {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥)
    (p₀ : ℕ) [Fact p₀.Prime]
    (hunr : KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
    (hlevel : ∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
      (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (c.level.comap (D.rationalInvolution.dividingLocalMap p₀
          ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
          Kaway)
    (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
    (hπp : ∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
      Nonempty (πf.Equiv (Representation.tprod
        (πp.representation.comp
          (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
        (πaway.ρ.comp ((MonoidHom.snd _ _).comp
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) :
    c.IsSphericalIrreducible (AlgebraicClosure K) πp := by
  obtain ⟨Kaway, hK⟩ := hlevel
  obtain ⟨πaway, ⟨e⟩⟩ := hπp
  have hne : p₀ ≠ 0 := (Fact.out : p₀.Prime).ne_zero
  refine ⟨hunr, ?_, ?_⟩
  · exact isIrreducible_baseChange_of_tprod πp.representation _ _
      (KottwitzUnramified.isIrreducible_of_repEquiv
        (KottwitzUnramified.scalarExtensionEquiv (AlgebraicClosure K) e) hirr)
  · refine fixedVectors_ne_bot_of_tprod πp.representation _ _ (inverseOpposite U.obj).subgroup
      c.level (fun x hx => ?_) ((fixedVectors_ne_bot_iff_of_equiv e _).1 hfix)
    let v₀ : {v : Global.FinitePlace ℚ // ((p₀ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} :=
      ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩
    obtain ⟨y, hy⟩ := (dividingLocalMap_rationalPrimePlace_bijective D.rationalInvolution p₀).2 x
    have hmem : (y, (1 : D.rationalInvolution.PrimeToPoints p₀)) ∈
        (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀ hne).toMulEquiv.toMonoidHom := by
      rw [hK]
      refine Subgroup.mem_prod.2 ⟨Subgroup.mem_comap.2 ?_, Kaway.one_mem⟩
      change D.rationalInvolution.dividingLocalMap p₀ v₀ y ∈ c.level
      rw [hy]
      exact hx
    obtain ⟨g, hg, hgy⟩ := Subgroup.mem_map.1 hmem
    have hg2 : D.rationalInvolution.finiteAdelicPointsSplit p₀ hne g = (y, 1) := hgy
    refine ⟨g, hg, ?_, ?_⟩
    · change D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀) g = x
      rw [← D.rationalInvolution.dividingLocalMap_finiteAdelicPointsSplit p₀ hne v₀ g, hg2]
      exact hy
    · change πaway.ρ (D.rationalInvolution.finiteAdelicPointsSplit p₀ hne g).2 = 1
      rw [hg2, map_one]

/-! ## Representations without fixed vectors at the level -/

section NoFixedVectors

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ) {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

local notation "Rλ" => FiniteCompletion K lam.1

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

/-- If `π_f` has no nonzero vector fixed by the level of `U`, the Hecke multiplicity space
`Hom_{H(U)}(π_f^U ⊗ K_λ, (H^i ⊗ K_λ)^U)` vanishes in every degree: `(π_f ⊗ K_λ)^U` is
`π_f^U ⊗ K_λ = 0`. -/
theorem subsingleton_cmHarrisHeckeMultiplicity_of_fixedVectors_eq_bot (i : ℕ)
    (hU : fixedVectors πf (inverseOpposite U.obj).subgroup = ⊥) :
    Subsingleton (heckeMultiplicity(i)).V := by
  have hτ := fixedVectors_baseChange_eq_bot (Ω := Rλ) πf _ hU
  refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
  have hx : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 hτ x.1 x.2)
  rw [hx]
  exact (LinearMap.map_zero f).trans (LinearMap.map_zero g).symm

/-- If `π_f` has no nonzero vector fixed by the level of `U`, the power-trace identity holds
at every place with `a = 0` and every `P`: the zero spaces with their identity maps are the
Hecke multiplicity spaces. -/
theorem cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot
    (hU : fixedVectors πf (inverseOpposite U.obj).subgroup = ⊥)
    (v : Global.FinitePlace F) (P : Polynomial K) : traceAt(v, 0, P) := by
  let j : Rλ →+* ℂ := (padicAlgClComplexEquiv _).toRingHom.comp
    (coefficientCompletionEmbedding lam.1)
  have hM : Subsingleton (ModuleCat.of Rλ PUnit.{1}) := inferInstanceAs (Subsingleton PUnit)
  refine ⟨j, fun _ => ModuleCat.of Rλ PUnit.{1}, fun _ => inferInstanceAs (Module.Finite Rλ PUnit),
    fun _ => LinearEquiv.refl _ _, ⟨0, fun k _ => ?_⟩, fun i _ => ?_⟩
  · refine (Finset.sum_eq_zero fun i _ => ?_).trans (by simp)
    rw [complexPowerTrace, Subsingleton.elim (_ ^ k) 0, map_zero, map_zero, mul_zero]
  · have := subsingleton_cmHarrisHeckeMultiplicity_of_fixedVectors_eq_bot D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U ℓ lam πf i.val hU
    exact ⟨LinearEquiv.ofSubsingleton _ _, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

end NoFixedVectors

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

/-! ## The power-trace identity for representations with fixed vectors -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.5)**, without weights, on the Harris CM tower at level `U`,
for `π_f` with a nonzero vector fixed by the level of `U`. Under the hypotheses of
`CMHarrisKottwitzPowerTraceIdentityStatement`, together with `π_f^U ≠ 0`, there are an
integer `a`, one witness for all places, coefficient places and derived-category instances,
and a finite set `S` of primes such that the following hold. In the source, the role of `a`
is played by the signed coefficient `a(π_f)` of (5.5), defined on printed p. 657.

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` of `ℚ` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic
  `P` of positive degree with nonzero constant term such that the power-trace identity
  `CMHarrisKottwitzAtPlaceTrace` holds at `v` with `a` and `P`;
* at every prime `p₀ ∉ S` where `F` is unramified, the level is a standard unramified chart
  level and `π_{p₀}` is a component of `π_f`: for every Kottwitz polynomial
  `P = P(π_{p₀}, F_v)` at `v = vθ` and every coefficient place above `ℓ ≠ p₀`, the
  power-trace identity holds at `vθ` with `a` and `P` ((5.5)). -/
def CMHarrisKottwitzFixedVectorPowerTraceStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥),
  ∃ (a : ℤ) (S : Finset ℕ),
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (T : Finset (Global.FinitePlace ℚ)),
      ∃ (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p), p ∉ T ∧ ℓ ≠ p ∧
        ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.eval 0 ≠ 0 ∧ traceAt(v.1, a, P)) ∧
    ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n,
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway) →
      ∀ πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
      (∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
        Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) →
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzPolynomial c θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) πp s P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ → traceAt(vθ, a, P)

/-! ## The reduction -/

set_option maxHeartbeats 1600000 in
/-- The power-trace identity for representations with nonzero fixed vectors at the level of
`U` gives the published `CMHarrisKottwitzPowerTraceIdentityStatement`. Without such vectors,
`a = 0` and `S = ∅` work, with zero models at every place. With them, `a` and `S` are those of
the hypothesis and `π_{p₀}` is spherical at every prime of the second clause
(`isSphericalIrreducible_of_fixedVectors_ne_bot`), so the non-spherical clause is vacuous. -/
theorem cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace
    (hfv : CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr
  by_cases hU : fixedVectors πf (inverseOpposite U.obj).subgroup = ⊥
  · have hzero (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
        [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
        (lam : FinitePlacesAbove K ℓ) (v : Global.FinitePlace F) (P : Polynomial K) :
        traceAt(v, 0, P) :=
      cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf hU v P
    refine ⟨0, ∅, fun ℓ _ _ lam T => ?_, fun p₀ _ _ _ c _ πp _ => ?_⟩
    · have : Infinite (Global.FinitePlace ℚ) :=
        Rat.HeightOneSpectrum.primesEquiv.infinite_iff.2 inferInstance
      obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (insert ℓ T)
      have hdeg : 0 < (Polynomial.X - Polynomial.C (1 : K)).natDegree := by
        rw [natDegree_X_sub_C]
        exact one_pos
      have hev : (Polynomial.X - Polynomial.C (1 : K)).eval 0 ≠ 0 := by simp
      exact ⟨p, Classical.arbitrary _, fun hpT => hp (Finset.mem_insert_of_mem hpT),
        fun hℓ => hp (hℓ ▸ Finset.mem_insert_self ℓ T), Polynomial.X - Polynomial.C 1,
        monic_X_sub_C 1, hdeg, hev, hzero ℓ lam _ _⟩
    · exact ⟨fun h0 => absurd rfl h0, fun θ _ P _ ℓ _ _ lam _ => hzero ℓ lam _ _,
        fun _ θ ℓ _ _ lam _ => hzero ℓ lam _ _⟩
  · obtain ⟨a, S, haux, hchart⟩ := @hfv hdiv hn hρ V _ _ πf hadm hirr hU
    refine ⟨a, S, haux, fun p₀ hp₀ hpS hunrF c hlevel πp hπp => ?_⟩
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hU p₀ hunrF c
      hlevel πp hπp
    exact ⟨fun _ => hsph, @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp,
      fun hns => absurd hsph hns⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
