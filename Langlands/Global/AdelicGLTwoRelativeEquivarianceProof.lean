import Langlands.Global.AdelicGLTwoRelativeEquivariance
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareSection
import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylIndices
import Langlands.Global.AdelicRelativeSpectralCorootChart
import Langlands.Global.LocalWavePacketParabolicIsoTransport
import Langlands.Global.GeneralLinearStandardFamilyBlockCharacters
import Langlands.Global.GeneralLinearResidualBlockSwapGramLine
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.GeneralLinearResidualBlockSwapScheme
import Langlands.Global.RankinSelberg.UnfoldingWeylCompact
import Langlands.Global.AdelicRankOneGaloisOrbitHeight
import Langlands.Global.EisensteinConstantTerm.Height
import Langlands.Global.AdelicEisensteinRightTranslation
import Langlands.Global.AdelicTwistedConvolutionFibres
import Langlands.Global.AdelicSliceGrowthFamily
import Langlands.Global.AdelicImaginaryInducedActionProof

/-! # Weyl reflection and exchanged Borel models for the relative transform of GL₂ over ℚ -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace GLTwoRelativeProof

/-! ### Real parameter spaces along an isomorphism of parabolics -/

section RelativeTransport

variable {F : Type} [Field F] [NumberField F] {G P P' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem map_id_apply' (x : AdelicGroupPoints F P) : map F P P (𝟙 P) x = x := by
  change x ≫ 𝟙 P.X = x
  exact Category.comp_id _

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem map_hom_inv (e : P' ≅ P) (x : AdelicGroupPoints F P) :
    map F P' P e.hom (map F P P' e.inv x) = x := by
  rw [← map_comp_apply_of_hom, e.inv_hom_id]
  exact map_id_apply' x

theorem pullback_mem_relative_iff (e : P' ≅ P) (p : P ⟶ G) (mu : RealCharacterParameter F P) :
    realCharacterParameterPullback e.hom mu ∈ relativeParameterSpace (F := F) (e.hom ≫ p) ↔
      mu ∈ relativeParameterSpace (F := F) p := by
  simp only [relativeParameterSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply,
    realParameterPairing_pullback, ← characterLog_map, map_comp_apply_of_hom]
  constructor
  · intro h x hx
    have := h (map F P P' e.inv x) (by rwa [map_hom_inv])
    rwa [map_hom_inv] at this
  · intro h x hx
    exact h _ hx

theorem relative_map_eq (e : P' ≅ P) (p : P ⟶ G) :
    (relativeParameterSpace (F := F) p).map
        ((realParameterRestrictIsoEquiv e : RealCharacterParameter F P ≃ₗ[ℝ] RealCharacterParameter F P') :
          RealCharacterParameter F P →ₗ[ℝ] RealCharacterParameter F P') =
      relativeParameterSpace (F := F) (e.hom ≫ p) := by
  ext mu'
  rw [Submodule.mem_map_equiv]
  obtain ⟨mu, rfl⟩ := (realParameterRestrictIsoEquiv e).surjective mu'
  rw [LinearEquiv.symm_apply_apply]
  exact (pullback_mem_relative_iff e p mu).symm

/-- The relative parameter spaces of `p` and of `e ≫ p` for an isomorphism `e`. -/
def relEquiv (e : P' ≅ P) (p : P ⟶ G) (p' : P' ⟶ G) (hp : p' = e.hom ≫ p) :
    relativeParameterSpace (F := F) p ≃ₗ[ℝ] relativeParameterSpace (F := F) p' := by
  subst hp
  exact (realParameterRestrictIsoEquiv e).ofSubmodules _ _ (relative_map_eq e p)

end RelativeTransport

/-! ### Inducing sections -/

section Sections

variable {F : Type} [Field F] [NumberField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {D : InductionData F G}

theorem same_vector (X : InducingParabolic D M) {h k : X.Space} {v : AdelicGroupPoints F G → ℂ}
    (hh : X.Represents h v) (hk : X.Represents k v) : h = k :=
  Subtype.ext (Lp.ext (hh.trans hk.symm))

theorem form_section (X : InducingParabolic D M) {h : X.Space} {v : AdelicGroupPoints F G → ℂ}
    (hv : X.IsForm v) (hh : X.Represents h v) : X.IsSection h v :=
  ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hh⟩

/-- The translate at an imaginary parameter of a section is again a section. -/
theorem param_section (X : InducingParabolic D M) {k h : X.Space} {v : AdelicGroupPoints F G → ℂ}
    (hv : X.IsSection h v) (lam : ComplexCharacterParameter F X.P) (y : AdelicGroupPoints F G)
    (hk : X.Represents k (X.hK.parameterRightAction lam y v)) :
    X.IsSection k (X.hK.parameterRightAction lam y v) := by
  refine ⟨?_, ?_, ?_, hk⟩
  · have hc := X.hK.continuous_heightPower lam
    have e : X.hK.parameterRightAction lam y v = fun g =>
        v (g * y) * X.hK.heightPower lam (g * y) / X.hK.heightPower lam g :=
      funext fun g => X.hK.parameterRightAction_apply lam y v g
    rw [e]
    exact ((hv.1.comp (continuous_id.mul continuous_const)).mul
      (hc.comp (continuous_id.mul continuous_const))).div hc (X.hK.heightPower_ne_zero _)
  · intro a ha g
    obtain ⟨q, hq⟩ := parabolicQuotientSubgroup_le_range X.iU X.l ha
    rw [X.hK.parameterRightAction_apply, X.hK.parameterRightAction_apply, mul_div_assoc,
      mul_div_assoc, mul_assoc a g y, hv.2.1 a ha]
    subst hq
    congr 1
    rw [← mul_assoc]
    exact X.hK.heightPower_ratio_map_mul lam q g y
  · intro a ha g
    rw [X.hK.parameterRightAction_apply, X.hK.parameterRightAction_apply, mul_div_assoc,
      X.hK.heightPower_ratio_map_mul, mul_assoc _ g y, hv.2.2.1 a ha]
    ring

/-- A norm-preserving linear endomorphism as a bounded operator. -/
def boundedOf {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : V →ₗ[ℂ] V)
    (hf : ∀ h, ‖f h‖ = ‖h‖) : V →L[ℂ] V :=
  f.mkContinuous 1 fun h => le_of_eq (by rw [hf, one_mul])

/-- On the compact subgroup every imaginary action is right translation. -/
theorem compact_action {X : InducingParabolic D M}
    {ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space}
    (hρ : IsImaginaryInducedAction X ρ) {σ : Representation ℂ (AdelicGroupPoints F G) X.Space}
    (hσ : X.IsRightAction σ) (mu : RealCharacterParameter F X.P) {k : AdelicGroupPoints F G}
    (hk : k ∈ D.K) (h : X.Space) : ρ mu k h = σ k h := by
  suffices H : boundedOf (ρ mu k) (hρ.norm mu k) = boundedOf (σ k) (hσ.norm k) from
    DFunLike.congr_fun H h
  apply InducingParabolic.ext_on_forms
  intro v hv x hx
  change ρ mu k x = σ k x
  apply same_vector X (hρ.translate hv hx mu k)
  have e : X.hK.parameterRightAction (imaginaryParameter F X.P mu) k v = fun g => v (g * k) :=
    funext fun g => X.hK.parameterRightAction_compact _ k hk v g
  rw [e]
  exact hσ.translate hv hx k

end Sections

/-! ### The data of the two Borels -/

open Langlands.GroupScheme.GeneralLinear

local notation "R" => CommRingCat.of ℚ
local notation "wt" => blockShapeWeight GLTwo.blocks
local notation "Gₐ" => AdelicGroupPoints ℚ GLTwo.G
local notation "e₀" => GLTwoTransfer.exchange
local notation "τA" => Langlands.TraceFormula.TwistedDiscrete.ProperLevi.adjoint
  (MulEquiv.refl (AdelicGroupPoints ℚ GLTwo.G)) GLTwoTransfer.exchange

theorem exchange_eq :
    e₀ = Automorphic.GroupSchemeFunctions.innerAdelicPoint ℚ GLTwo.G GLTwo.w := by
  rw [Automorphic.GroupSchemeFunctions.innerAdelicPoint_eq_rational,
    AdelicGroupPoints.constantPoint_base_eq_rationalCoeffEquiv]
  rfl

theorem permGL_eq_permutation (A : Type) [CommRing A] (σ : Equiv.Perm (Fin 2)) :
    Langlands.GroupScheme.GeneralLinear.permGL A σ = Langlands.GeneralLinear.permutation 2 A σ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Langlands.GeneralLinear.permutation_entry]
  change permMatrix A σ i j = _
  rw [permMatrix, Matrix.of_apply]
  exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl

theorem exchange_mem (b : GLTwoBorels) : e₀ ∈ b.D.K := by
  rw [b.compact, exchange_eq]
  change GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
    (Automorphic.GroupSchemeFunctions.innerAdelicPoint ℚ GLTwo.G
      (permPoint R (Equiv.swap (0 : Fin 2) 1))) ∈ PrimitiveAdelicHeight.standardCompact ℚ 2
  rw [GeneralLinearResidual.adelicHomeomorph_innerAdelicPoint_permPoint, permGL_eq_permutation]
  exact RankinSelbergGlobal.permutation_mem_standardCompact ℚ 2 _

theorem conj_mem (b : GLTwoBorels) {k : Gₐ} (hk : k ∈ b.D.K) : e₀ * k * e₀⁻¹ ∈ b.D.K :=
  b.D.K.mul_mem (b.D.K.mul_mem (exchange_mem b) hk) (b.D.K.inv_mem (exchange_mem b))

theorem map_K_eq (b : GLTwoBorels) : b.D.K.map (τA).toMonoidHom = b.D.K := by
  apply le_antisymm
  · rintro _ ⟨k, hk, rfl⟩
    exact conj_mem b hk
  · intro k hk
    refine ⟨e₀⁻¹ * k * e₀, b.D.K.mul_mem (b.D.K.mul_mem (b.D.K.inv_mem (exchange_mem b)) hk)
      (exchange_mem b), ?_⟩
    change e₀ * (MulEquiv.refl Gₐ (e₀⁻¹ * k * e₀)) * e₀⁻¹ = k
    rw [MulEquiv.refl_apply]
    group

theorem form_K_congr (b : GLTwoBorels) {K' : Subgroup Gₐ} (hK : K' = b.D.K)
    (hc : IsCompact (K' : Set Gₐ)) (φ : Gₐ → ℂ)
    (h : IsSquareIntegrableInducedForm K' hc b.D.rho b.D.hsmooth b.D.hcalc b.Y.p b.Y.iU b.Y.l φ) :
    b.Y.IsForm φ := by
  subst hK
  exact h

/-! ### The reflection -/

theorem isWeylConjugation_reflection (b : GLTwoBorels) :
    IsWeylConjugation b.X.p b.X.l b.X.p b.X.l GLTwo.w (GLTwoRelative.reflection b) := by
  refine ⟨inferInstance, ?_⟩
  have h1 : b.X.l ≫ b.X.p ≫ (GLTwo.G.innerIso GLTwo.w).hom =
      b.ordinary.levi.hom ≫ b.X.l ≫ b.X.p := by
    rw [b.ordinary.embedding, ← Category.assoc, b.ordinary.onLevi, Category.assoc,
      b.compatible.levi]
  rw [← cancel_mono (GLTwo.G.innerIso GLTwo.w).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h1, Iso.inv_hom_id_assoc]

theorem w_not_mem_levi (y : Over.mk (𝟙 (Spec R)) ⟶ GLTwo.M.X) :
    GLTwo.w ≠ y ≫ (blockLeviHom (Fin 2) R wt).hom.hom := by
  intro h
  have hm : GLTwo.w ∈ (blockLevi (Fin 2) R wt).carrier (Over.mk (𝟙 (Spec R))) := by
    rw [← (isRepresentedBy_blockLevi (Fin 2) R wt).2, SubgroupFunctor.mem_range]
    exact ⟨y, h.symm⟩
  have h10 := (mem_blockLevi wt).mp hm 1 0
    (by rw [GLTwoBorelsProof.wt_zero, GLTwoBorelsProof.wt_one]; decide)
  have hp : pointsEquiv (Fin 2) R (Over.mk (𝟙 (Spec R))) GLTwo.w =
      Langlands.GroupScheme.GeneralLinear.permGL _ (Equiv.swap (0 : Fin 2) 1) := by
    rw [GLTwo.w, permPoint, MulEquiv.apply_symm_apply]
  rw [hp] at h10
  change permMatrix _ (Equiv.swap (0 : Fin 2) 1) 1 0 = 0 at h10
  rw [permMatrix, Matrix.of_apply, ite_eq_left (by decide)] at h10
  have h' := congrArg (fun x => (Scheme.ΓSpecIso R).hom.hom x) h10
  simp at h'

theorem reflection_ne_one (b : GLTwoBorels) :
    weylParameter b.X.l (GLTwoRelative.reflection b) b.X.π ≠
      weylParameter b.X.l (𝟙 GLTwo.M) b.X.π := by
  intro he
  obtain ⟨y, hy⟩ := IsWeylConjugation.exists_levi_of_weylParameter_eq b.D.hG
    b.X.r.isCompatible.parabolic b.X.r.isCompatible.levi b.X.hπ isWeylConjugation_one
    (isWeylConjugation_reflection b) he.symm
  rw [one_mul, b.diagonal] at hy
  exact w_not_mem_levi y hy

theorem X_p_eq (b : GLTwoBorels) :
    b.X.p = (b.upper ≪≫ (GeneralLinearStandardFamily.parabolicIso ℚ GLTwo.blocks).symm).hom ≫
      (GeneralLinearStandardFamily.family ℚ 2).p
        (GeneralLinearStandardFamily.blockIndex ℚ 2 GLTwo.blocks) := by
  rw [← GeneralLinearStandardFamily.parabolicIso_hom_comp ℚ GLTwo.blocks, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, b.upperMap]

theorem exists_lineChart (b : GLTwoBorels) :
    Nonempty ((Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := ℚ) b.X.p) := by
  obtain ⟨E, -⟩ := (GeneralLinearStandardFamily.family ℚ 2).relativeSpectralCorootChart
    (GeneralLinearStandardFamily.blockIndex ℚ 2 GLTwo.blocks)
  let e1 := GeneralLinearStandardFamily.relativeSimpleRootsEquivFinOne ℚ GLTwo.blocks rfl
  exact ⟨((LinearEquiv.funCongrLeft ℝ ℝ e1.symm).trans E).trans
    (relEquiv _ _ _ (X_p_eq b))⟩

theorem finrank_relative (b : GLTwoBorels) :
    Module.finrank ℝ (relativeParameterSpace (F := ℚ) b.X.p) = 1 := by
  obtain ⟨er⟩ := exists_lineChart b
  rw [← er.finrank_eq, Module.finrank_fin_fun]

theorem reflection_neg (b : GLTwoBorels)
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := ℚ) b.X.p) (x : Fin 1 → ℝ) :
    realWeylParameter b.X.l (GLTwoRelative.reflection b) b.X.π (er x) =
      (er (-x) : RealCharacterParameter ℚ b.X.P) := by
  rcases KazhdanPatterson.RankTwoMoments.selfWeyl_sign b.X.r b.X.hπ er
      (isWeylConjugation_reflection b) with h | h
  · exfalso
    apply reflection_ne_one b
    apply KazhdanPatterson.RankTwoMoments.weylParameter_eq_of_line_eq b.X.r b.D.hG b.X.hπ er
      (isWeylConjugation_reflection b) isWeylConjugation_one
    intro z
    rw [h z, realWeylParameter_id b.X.r b.X.hπ, LinearMap.id_apply]
  · exact h x

theorem isReflection (b : GLTwoBorels) : GLTwoRelative.IsReflection b := by
  obtain ⟨er⟩ := exists_lineChart b
  refine ⟨isWeylConjugation_reflection b, finrank_relative b, fun ν hν => ?_⟩
  obtain ⟨x, hx⟩ := er.surjective ⟨ν, hν⟩
  have h := reflection_neg b er x
  rw [hx, map_neg, hx] at h
  exact h

/-! ### The Weyl index set of the upper Borel -/

theorem index_aux (b : GLTwoBorels) {m : ℕ} (hm : m = 1)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := ℚ) b.X.p)
    {Idx : Type} {u : Idx → (Over.mk (𝟙 (Spec R)) ⟶ GLTwo.G.X)} {d : Idx → (GLTwo.M ⟶ GLTwo.M)}
    (hd : ∀ j, IsWeylConjugation b.X.p b.X.l b.X.p b.X.l (u j) (d j))
    (hinj : Function.Injective (fun j => weylParameter b.X.l (d j) b.X.π))
    (hsur : ∀ σ ∈ weylParameterSet b.X.p b.X.l b.X.p b.X.l b.X.π,
      ∃ j, weylParameter b.X.l (d j) b.X.π = σ)
    (τ : Idx → (Fin m → ℝ) → (Fin m → ℝ))
    (coord : ∀ t y, (er (τ t y) : RealCharacterParameter ℚ b.X.P) =
      realWeylParameter b.X.l (d t) b.X.π (er y)) :
    ∃ t₀ t₁ : Idx, t₀ ≠ t₁ ∧ (∀ t, t = t₀ ∨ t = t₁) ∧ (∀ x, τ t₀ x = x) ∧
      ∀ x, τ t₁ x = -x := by
  subst hm
  obtain ⟨e, he⟩ := KazhdanPatterson.RankTwoMoments.exists_signIndex b.X.r b.D.hG b.X.hπ er
    (isWeylConjugation_reflection b) (reflection_ne_one b) hd hinj hsur
  refine ⟨e false, e true, fun h => Bool.false_ne_true (e.injective h), fun t => ?_,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := e.surjective t
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  · apply er.injective
    apply Subtype.val_injective
    rw [coord, he]
    rfl
  · apply er.injective
    apply Subtype.val_injective
    rw [coord, he]
    rfl

theorem hasReflectionIndex (b : GLTwoBorels) : GLTwoRelative.HasReflectionIndex b := by
  intro S
  have hm : S.m () = 1 := by
    have h := (S.er ()).finrank_eq
    rw [Module.finrank_fin_fun] at h
    exact h.trans (finrank_relative b)
  exact ⟨hm, index_aux b hm (S.er ()) (S.weyl () ()) (S.inj () ()) (S.surj () ())
    (S.τ () ()) (S.coord () ())⟩

/-! ### Transport of the imaginary actions -/

theorem restrict_imaginary {P P' : GroupScheme (Spec R)} (f : P' ⟶ P)
    (z : RealCharacterParameter ℚ P) :
    parameterRestrict f (imaginaryParameter ℚ P z) =
      imaginaryParameter ℚ P' (realCharacterParameterPullback f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem pullback_realWeyl (b : GLTwoBorels) (ν : RealCharacterParameter ℚ b.X.P) :
    realCharacterParameterPullback b.ordinary.parabolic.hom
      (realWeylParameter b.X.l (GLTwoRelative.reflection b) b.Y.π ν) = ν := by
  have h : b.ordinary.parabolic.hom ≫ b.Y.π ≫ b.ordinary.levi.inv ≫ b.X.l =
      b.X.π ≫ 𝟙 GLTwo.M ≫ b.X.l := by
    rw [← Category.assoc, ← b.ordinary.projection, Category.assoc, Iso.hom_inv_id_assoc,
      Category.id_comp]
  change (realCharacterParameterPullback b.ordinary.parabolic.hom).comp
    (realCharacterParameterPullback (b.Y.π ≫ b.ordinary.levi.inv ≫ b.X.l)) ν = ν
  rw [← realCharacterParameterPullback_comp, h]
  change realWeylParameter b.X.l (𝟙 GLTwo.M) b.X.π ν = ν
  rw [realWeylParameter_id b.X.r b.X.hπ, LinearMap.id_apply]

theorem heightPower_exchange (b : GLTwoBorels)
    (hadj : ∀ g, AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.G.innerIso GLTwo.w).hom g =
      τA g)
    (ν : RealCharacterParameter ℚ b.X.P) (g : Gₐ) :
    b.Y.hK.heightPower (imaginaryParameter ℚ b.Y.P
        (realWeylParameter b.X.l (GLTwoRelative.reflection b) b.Y.π ν)) (e₀ * g * e₀⁻¹) =
      b.X.hK.heightPower (imaginaryParameter ℚ b.X.P ν) g := by
  obtain ⟨q, k, hk, hg⟩ := b.X.hK.exists_eq g
  have hf : map ℚ b.Y.P GLTwo.G b.Y.p (map ℚ b.X.P b.Y.P b.ordinary.parabolic.hom q) *
      (e₀ * k * e₀⁻¹) = e₀ * g * e₀⁻¹ := by
    rw [← map_comp_apply_of_hom, ← b.ordinary.embedding, map_comp_apply_of_hom, hadj,
      adjoint_apply, ← hg, MulEquiv.refl_apply]
    group
  unfold IsIwasawaCompact.heightPower
  rw [b.X.hK.height_eq hk hg, b.Y.hK.height_eq (conj_mem b hk) hf, characterLog_map,
    ← complexParameterPairing_parameterRestrict, restrict_imaginary, pullback_realWeyl]

theorem transported_form (b : GLTwoBorels)
    (hadj : ∀ g, AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.G.innerIso GLTwo.w).hom g =
      τA g)
    (v : Gₐ → ℂ) (hv : b.X.IsForm v) : b.Y.IsForm (fun g => v (e₀⁻¹ * g * e₀)) := by
  let H : b.X.Transport b.Y (τA) := ⟨b.compatible, GLTwo.G.innerIso GLTwo.w,
    b.ordinary.parabolic, b.ordinary.levi, b.ordinary.radical, hadj, b.ordinary.embedding,
    b.ordinary.onLevi, b.ordinary.onRadical⟩
  have hL := (TransferSquare.imageCompact H).1
  have hf := TransferSquare.form H TraceFormula.TwistedDiscrete.inducingFormPullback hL 1
    continuous_const (fun _ _ => rfl) v hv
  have hs : ∀ g, (τA).symm g = e₀⁻¹ * g * e₀ := fun g => (τA).injective (by
    rw [MulEquiv.apply_symm_apply, adjoint_apply, MulEquiv.refl_apply]
    group)
  have hfun : InducingParabolic.transportSection (τA) 1 v = fun g => v (e₀⁻¹ * g * e₀) := by
    funext g
    simp only [InducingParabolic.transportSection, hs, MonoidHom.one_apply, Circle.coe_one,
      one_mul]
  rw [hfun] at hf
  exact form_K_congr b (map_K_eq b) hL.isCompact _ hf

theorem exchange_intertwine (b : GLTwoBorels)
    (hadj : ∀ g, AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G (GLTwo.G.innerIso GLTwo.w).hom g =
      τA g)
    {ρX : RealCharacterParameter ℚ b.X.P → Representation ℂ Gₐ b.X.Space}
    {ρY : RealCharacterParameter ℚ b.Y.P → Representation ℂ Gₐ b.Y.Space}
    (hX : IsImaginaryInducedAction b.X ρX) (hY : IsImaginaryInducedAction b.Y ρY)
    (S : b.X.Space ≃ₗᵢ[ℂ] b.Y.Space)
    (hS : ∀ h v, b.X.IsSection h v → b.Y.IsSection (S h) (fun g => v (e₀⁻¹ * g * e₀)))
    (ν : RealCharacterParameter ℚ b.X.P) (y : Gₐ) (h : b.X.Space) :
    S (ρX ν y h) = ρY (realWeylParameter b.X.l (GLTwoRelative.reflection b) b.Y.π ν)
      (e₀ * y * e₀⁻¹) (S h) := by
  set mu := realWeylParameter b.X.l (GLTwoRelative.reflection b) b.Y.π ν with hmu
  suffices H : S.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (boundedOf (ρX ν y) (hX.norm ν y)) =
      (boundedOf (ρY mu (e₀ * y * e₀⁻¹)) (hY.norm mu _)).comp
        S.toContinuousLinearEquiv.toContinuousLinearMap from DFunLike.congr_fun H h
  apply InducingParabolic.ext_on_forms
  intro v hv x hx
  change S (ρX ν y x) = ρY mu (e₀ * y * e₀⁻¹) (S x)
  have hxs := form_section b.X hv hx
  have h2 := hS _ _ (param_section b.X hxs _ y (hX.translate hv hx ν y))
  have h3 := hS x v hxs
  have h4 := hY.translate (transported_form b hadj v hv) h3.2.2.2 mu (e₀ * y * e₀⁻¹)
  apply same_vector b.Y h2.2.2.2
  convert h4 using 1
  funext g
  have hp1 : ∀ g' : Gₐ, b.Y.hK.heightPower (imaginaryParameter ℚ b.Y.P mu) g' =
      b.X.hK.heightPower (imaginaryParameter ℚ b.X.P ν) (e₀⁻¹ * g' * e₀) := fun g' => by
    rw [hmu, ← heightPower_exchange b hadj ν]
    congr 1
    group
  have k1 : e₀⁻¹ * (g * (e₀ * y * e₀⁻¹)) * e₀ = e₀⁻¹ * g * e₀ * y := by group
  simp only [IsIwasawaCompact.parameterRightAction_apply, hp1]
  rw [k1]

theorem standard_intertwine (b : GLTwoBorels)
    {ρX : RealCharacterParameter ℚ b.X.P → Representation ℂ Gₐ b.X.Space}
    {ρY : RealCharacterParameter ℚ b.Y.P → Representation ℂ Gₐ b.Y.Space}
    (hX : IsImaginaryInducedAction b.X ρX) (hY : IsImaginaryInducedAction b.Y ρY)
    (I : b.Y.Space →L[ℂ] b.X.Space) (hI : b.Y.IsStandardAtZero b.X I) (y : Gₐ)
    (h : b.Y.Space) : I (ρY 0 y h) = ρX 0 y (I h) :=
  InducingParabolic.IsStandardAtZero.intertwine b.compatible
    ((imaginaryInducedAction b.Y).2 ρY hY).1 ((imaginaryInducedAction b.X).2 ρX hX).1 hI y h

theorem transport (b : GLTwoBorels) : GLTwoRelative.IsTransportCompatible b := by
  intro ρX ρY hX hY
  obtain ⟨-, ⟨-, hadj, htr⟩, -⟩ := glTwoTransfer
  obtain ⟨⟨B⟩, ⟨C⟩, hT⟩ := htr b
  obtain ⟨T, -, hsec, htrans, -, -⟩ := hT B C
  refine ⟨⟨T 1, fun h v hv => ?_, fun ν y h => ?_⟩,
    fun I hI y h => standard_intertwine b hX hY I hI y h⟩
  · simpa only [mul_one, MulEquiv.refl_symm, MulEquiv.refl_apply] using hsec 1 h v hv
  · have hS : ∀ h v, b.X.IsSection h v →
        b.Y.IsSection (T e₀ h) (fun g => v (e₀⁻¹ * g * e₀)) :=
      fun h v hv => hsec _ h v hv
    set mu := realWeylParameter b.X.l (GLTwoRelative.reflection b) b.Y.π ν
    have hA : ∀ z : b.Y.Space, ρY mu e₀⁻¹ z = C.ρ e₀⁻¹ z := fun z =>
      compact_action hY C.right mu (b.D.K.inv_mem (exchange_mem b)) z
    rw [htrans 1 (ρX ν y h), htrans 1 h, one_mul, exchange_intertwine b hadj hX hY _ hS ν y h,
      ← hA, ← hA, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      show e₀⁻¹ * (e₀ * y * e₀⁻¹) = y * e₀⁻¹ by group]

end GLTwoRelativeProof

open GLTwoRelativeProof in
/-- Proof of `GLTwoRelativeEquivarianceStatement`. -/
theorem glTwoRelativeEquivariance : GLTwoRelativeEquivarianceStatement :=
  ⟨glTwoBorels, fun b => ⟨isReflection b, hasReflectionIndex b, transport b⟩⟩

end Langlands.Global
