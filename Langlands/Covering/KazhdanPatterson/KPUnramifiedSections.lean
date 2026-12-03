import Langlands.Covering.KazhdanPatterson.KPUnramifiedTwist
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Induction.Equivalences

/-! # The unramified sections of the actual genuine principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (IsUniformizingElement)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple trivialRadicalCharacter)
open Induction (SmoothFunctions eval smoothFunctionOf)

attribute [local instance] trivialCoefficientAction

universe uG uV uW u

section FunctionTransport

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {P : Subgroup G} {A : Representation ℂ P V} {B : Representation ℂ P W}
  (e : V ≃ₗ[ℂ] W) (χ : P → ℂˣ) (m : G → ℂˣ) (K : OpenSubgroup G)
  (hcov : ∀ p : P, ∀ x, m ((p : G) * x) = χ p * m x)
  (hK : ∀ k : K, ∀ x, m (x * (k : G)) = m x)
  (he : ∀ p v, B p (e v) = (χ p : ℂ) • e (A p v))

private def multiplySection (f : SmoothFunctions P A) : SmoothFunctions P B := by
  let J := f.property.choose
  have hJ := f.property.choose_spec
  refine smoothFunctionOf P B (fun x => (m x : ℂ) • e (eval P A f x)) ?_ (J ⊓ K) ?_
  · intro p x
    rw [hcov, Induction.eval_covariant, map_smul, he, Units.val_mul, mul_smul, smul_comm]
  · intro k x
    have hfx : eval P A f (x * (k : G)) = eval P A f x :=
      congrArg (fun F : Induction.EquivariantFunctions P A => F.val x) (hJ ⟨_, k.property.1⟩)
    rw [hK ⟨_, k.property.2⟩, hfx]

omit [IsTopologicalGroup G] in
private theorem multiplySection_eval (f : SmoothFunctions P A) (x : G) :
    eval P B (multiplySection e χ m K hcov hK he f) x = (m x : ℂ) • e (eval P A f x) := rfl

private def multiplySectionEquiv : SmoothFunctions P A ≃ₗ[ℂ] SmoothFunctions P B where
  toFun := multiplySection e χ m K hcov hK he
  invFun := multiplySection e.symm (fun p => (χ p)⁻¹) (fun x => (m x)⁻¹) K
    (fun p x => by rw [hcov, mul_inv_rev, mul_comm])
    (fun k x => by rw [hK k x]) (by
      intro p w
      apply e.injective
      have hw := he p (e.symm w)
      rw [e.apply_symm_apply] at hw
      rw [map_smul, e.apply_symm_apply, hw, smul_smul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul])
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change eval P A (multiplySection _ _ _ _ _ _ _ (multiplySection _ _ _ _ _ _ _ f)) x = eval P A f x
    simp only [multiplySection_eval, map_smul, LinearEquiv.symm_apply_apply, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change eval P B (multiplySection _ _ _ _ _ _ _ (multiplySection _ _ _ _ _ _ _ f)) x = eval P B f x
    simp only [multiplySection_eval, map_smul, LinearEquiv.apply_symm_apply, smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change eval P B (multiplySection e χ m K hcov hK he (f + g)) x =
      eval P B (multiplySection e χ m K hcov hK he f) x +
        eval P B (multiplySection e χ m K hcov hK he g) x
    rw [multiplySection_eval, multiplySection_eval, multiplySection_eval]
    change (m x : ℂ) • e (eval P A f x + eval P A g x) = _
    rw [map_add, smul_add]
  map_smul' a f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change eval P B (multiplySection e χ m K hcov hK he (a • f)) x =
      a • eval P B (multiplySection e χ m K hcov hK he f) x
    rw [multiplySection_eval, multiplySection_eval]
    change (m x : ℂ) • e (a • eval P A f x) = _
    rw [map_smul, smul_comm]

omit [IsTopologicalGroup G] in
private theorem multiplySectionEquiv_eval (f : SmoothFunctions P A) (x : G) :
    eval P B (multiplySectionEquiv e χ m K hcov hK he f) x = (m x : ℂ) • e (eval P A f x) := rfl

private theorem covariance_twist_equiv
    {G' : Type uG} [Group G'] [TopologicalSpace G'] (T : Triple G')
    (θ : ClosedSemidirect.Character T) (δ ν : T.M →* ℂˣ)
    {V' : Type uV} [AddCommGroup V'] [Module ℂ V']
    {W' : Type uW} [AddCommGroup W'] [Module ℂ W']
    {A' : Representation ℂ T.M V'} {B' : Representation ℂ T.M W'}
    (J : (twist ν A').Equiv B') (p : T.P) (f : V') :
    θ.covariance δ B' p (J f) = (ν (T.projection p) : ℂ) • J (θ.covariance δ A' p f) := by
  let m := T.projection p
  let c := (θ.inflation p : ℂ) * (δ m : ℂ)
  have he := LinearMap.congr_fun (J.isIntertwining' m) f
  change J ((ν m : ℂ) • A' m f) = B' m (J f) at he
  change c • B' m (J f) = (ν m : ℂ) • J (c • A' m f)
  calc
    _ = c • J ((ν m : ℂ) • A' m f) := congrArg (c • ·) he.symm
    _ = _ := by
      change c • J.toLinearEquiv ((ν m : ℂ) • A' m f) =
        (ν m : ℂ) • J.toLinearEquiv (c • A' m f)
      rw [map_smul, map_smul, smul_comm c]

end FunctionTransport

section TorusTransport

variable {M : Type uG} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  (S : Subgroup M) (ω : S →* ℂˣ) (ν : Induction.SmoothCharacter ℂ M)

private abbrev scalarTwist := characterRepresentation (ω * ν.toMonoidHom.comp S.subtype)

private def scalarTwistEquiv : (twist (ν.toMonoidHom.comp S.subtype) (characterRepresentation ω)).Equiv
    (scalarTwist S ω ν) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) (by
    intro p
    apply LinearMap.ext
    intro v
    change (ν.toMonoidHom p.val : ℂ) * ((ω p : ℂ) * v) =
      ((ω p * ν.toMonoidHom p.val : ℂˣ) : ℂ) * v
    rw [Units.val_mul]
    ring)

private def torusTwistEquiv :
    (twist ν.toMonoidHom (Induction.smoothInduced S (characterRepresentation ω))).Equiv
      (Induction.smoothInduced S (scalarTwist S ω ν)) :=
  (Induction.smoothInductionTwistEquiv S ν (characterRepresentation ω)).trans
    (Induction.smoothInducedEquiv S (scalarTwistEquiv S ω ν))

private theorem torusTwistEquiv_eval (f : SmoothFunctions S (characterRepresentation ω)) (m : M) :
    eval S (scalarTwist S ω ν) (torusTwistEquiv S ω ν f) m =
      (ν.toMonoidHom m : ℂ) * eval S (characterRepresentation ω) f m := rfl

end TorusTransport

section CoveredTransport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε) (z : Fin (s + 1) → ℂˣ)

/-- The Iwasawa multiplier pulled back along the actual cover projection. -/
def kpUnramifiedMultiplier (x : σ.Extension) : ℂˣ :=
  kpUnramifiedIwasawaMultiplier hϖ z (projection σ x)

local notation "B₀" => BlockShape.singletons (s + 1)
local notation "T" => kpParabolicTriple σ D hn B₀
local notation "ν₀" => kpUnramifiedTorusCharacter hϖ σ z
local notation "Φ" => kpUnramifiedMultiplier hϖ z

private theorem kpUnramifiedMultiplier_covariant :
    letI := D.topology
    ∀ (p : (T).P) (x : σ.Extension), Φ (p.val * x) = ν₀ ((T).projection p) * Φ x := by
  let : TopologicalSpace σ.Extension := D.topology
  intro p x
  let u := ((T).decomposition p).1
  let m := ((T).decomposition p).2
  have hp : (u : σ.Extension) * (m : σ.Extension) = p.val := (T).decomposition_val p
  have hu := kpParabolicRadical_projection_mem_upperUnipotent σ D hn B₀ u.property
  change Φ (p.val * x) = ν₀ m * Φ x
  rw [← hp, kpUnramifiedMultiplier, map_mul, map_mul, mul_assoc,
    kpUnramifiedIwasawaMultiplier_unipotent_mul hϖ z _ hu,
    ← diagonalUnits_kpTorusCoordinates σ m,
    kpUnramifiedIwasawaMultiplier_diagonalUnits_mul]
  rfl

/-- Multiplication by the Iwasawa monomial gives a linear equivalence from
    the actual genuine principal series to its unramified twist. -/
def KPPrincipalSeriesCharacter.unramifiedSectionEquiv :
    letI := D.topology
    (P.principalSeries hn).obj ≃ₗ[ℂ] ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).principalSeries hn).obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_locallyCompactSpace F _
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let ν : Induction.SmoothCharacter ℂ (leviPreimage B₀ σ) :=
    ⟨ν₀, by
      change IsOpen ((ν₀).ker : Set (leviPreimage B₀ σ))
      exact (isLocallyConstant_kpUnramifiedTorusCharacter hϖ σ D z).isOpen_fiber 1⟩
  letI : IsTopologicalGroup ↥(leviPreimage B₀ σ) :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup (leviPreimage B₀ σ).subtype
  let J := torusTwistEquiv P.subgroup P.character ν
  let K := (Conductor.UnramifiedPrincipalSeries.integralOpenSubgroup (F := F) s).comap
    (projection σ) D.continuous_projection
  refine multiplySectionEquiv J.toLinearEquiv (fun p => ν₀ ((T).projection p)) Φ K
    (kpUnramifiedMultiplier_covariant hϖ hn z) ?_ ?_
  · intro k x
    change kpUnramifiedIwasawaMultiplier hϖ z (projection σ (x * (k : σ.Extension))) = _
    rw [map_mul]
    exact kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ k.property
  · exact covariance_twist_equiv T (trivialRadicalCharacter T) (T).halfModulus ν.toMonoidHom J

/-- Scalar values of the section are the original values multiplied by the
    prescribed Iwasawa factor. -/
theorem KPPrincipalSeriesCharacter.unramifiedSectionEquiv_scalarValue :
    letI := D.topology
    ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
          (P.unramifiedSectionEquiv hϖ hn z f) x =
        (Φ x : ℂ) * P.scalarValue hn f x := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f x
  change (Φ x : ℂ) * ((ν₀ 1 : ℂ) * P.scalarValue hn f x) = _
  rw [map_one, Units.val_one, one_mul]

/-- Unramified transport commutes with the action of the preimage of the
    integral subgroup. -/
theorem KPPrincipalSeriesCharacter.unramifiedSectionEquiv_integral_action
    (k : σ.Extension) (hk : projection σ k ∈
      Conductor.integralSubgroup (ValuativeRel.valuation F).integer s) :
    letI := D.topology
    ∀ f : (P.principalSeries hn).obj,
      P.unramifiedSectionEquiv hϖ hn z ((P.principalSeries hn).obj.representation k f) =
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).principalSeries hn).obj.representation
          k (P.unramifiedSectionEquiv hϖ hn z f) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro f
  apply (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue_injective hn
  funext x
  simp only [KPPrincipalSeriesCharacter.unramifiedSectionEquiv_scalarValue,
    KPPrincipalSeriesCharacter.scalarValue_action, kpUnramifiedMultiplier, map_mul,
    kpUnramifiedIwasawaMultiplier_mul_integral hϖ z _ hk]

end CoveredTransport

end Langlands.KazhdanPatterson
