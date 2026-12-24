import Langlands.Endoscopy.Cover.DeltaIIITwoCocycleTransportProof
import Langlands.Endoscopy.Cover.FiniteSplittingDescent
import Langlands.GroupScheme.SplitExistence.RootDatumOf

/-! # Finite Galois descent of the quasi-split choices of Langlands–Shelstad §3 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open TransferFactor Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative

universe u v v' w x y

section Pullback

variable {ι : Type w} {X X' : Type x} [AddCommGroup X] [AddCommGroup X']
  {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']

/-- The pullback of a root pairing `P'` on `(X', Y')` along isomorphisms `eX : X ≃ X'` and
`eY : Y ≃ Y'`: the root pairing on `(X, Y)` with roots `eX⁻¹(α_i)`, coroots `eY⁻¹(α_i^∨)` and
pairing `⟨a, b⟩ = ⟨eX a, eY b⟩'`. -/
def pairingPullback (P' : RootPairing ι ℤ X' Y') (eX : X ≃+ X') (eY : Y ≃+ Y') :
    RootPairing ι ℤ X Y :=
  P'.map (Equiv.refl ι) eX.symm.toIntLinearEquiv eY.symm.toIntLinearEquiv

variable (P' : RootPairing ι ℤ X' Y') (eX : X ≃+ X') (eY : Y ≃+ Y')

theorem pairingPullback_root (i : ι) : (pairingPullback P' eX eY).root i = eX.symm (P'.root i) :=
  rfl

theorem pairingPullback_coroot (i : ι) :
    (pairingPullback P' eX eY).coroot i = eY.symm (P'.coroot i) :=
  rfl

theorem pairingPullback_toLinearMap (a : X) (b : Y) :
    (pairingPullback P' eX eY).toLinearMap a b = P'.toLinearMap (eX a) (eY b) := by
  simp [pairingPullback, RootPairing.map]

/-- The pullback of a base `b'` of `P'` to `pairingPullback P' eX eY`, through Mathlib's
`RootPairing.Base.map` along the isomorphism `rootPairingMapEquiv`. -/
def basePullback (b' : P'.Base) : (pairingPullback P' eX eY).Base :=
  b'.map (SplitExistence.rootPairingMapEquiv P' eX.symm.toIntLinearEquiv eY.symm.toIntLinearEquiv)

theorem basePullback_support (b' : P'.Base) : (basePullback P' eX eY b').support = b'.support := by
  classical
  simp [basePullback, RootPairing.Base.map, SplitExistence.rootPairingMapEquiv]

/-- If `eX`, `eY` transport some root pairing `P` to `P₀'`, they transport the pullback of any
root pairing `P'` on `(X', Y')` to `P'`: the action clauses of `IsPairingTransport` do not involve
the root pairing. -/
theorem IsPairingTransport.pairingPullback {W : Type u} [Group W] {Γ : Type v} [Group Γ]
    {Γ' : Type v'} [Group Γ'] {q : W →* Γ} {q' : W →* Γ'} {ρX : Representation ℤ Γ X}
    {ρY : Representation ℤ Γ Y} {ρX' : Representation ℤ Γ' X'} {ρY' : Representation ℤ Γ' Y'}
    {ι₀ : Type w} {P : RootPairing ι₀ ℤ X Y} {P₀' : RootPairing ι₀ ℤ X' Y'}
    (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P₀' eX eY) :
    IsPairingTransport q q' ρX ρY ρX' ρY' (Cover.pairingPullback P' eX eY) P' eX eY where
  actX := h.actX
  actY := h.actY
  pairing a b := (pairingPullback_toLinearMap P' eX eY a b).symm
  root i := by rw [pairingPullback_root, AddEquiv.apply_symm_apply]
  coroot i := by rw [pairingPullback_coroot, AddEquiv.apply_symm_apply]

end Pullback

/-- `QuasiSplitChoiceDescentStatement` follows from `FiniteSplittingDescentStatement` and
`DeltaIIITwoCocycleTransportStatement`. -/
theorem quasiSplitChoiceDescent_of (hdesc : FiniteSplittingDescentStatement.{u, u, u})
    (htr : DeltaIIITwoCocycleTransportStatement.{u, u, u, u, u, u, u}) :
    QuasiSplitChoiceDescentStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH γH γG
    c hc hG E _ _ hT
  obtain ⟨eX, eY, heX, heY, -, -, -, hGdesc⟩ := hdesc F E K c.torus hT
  obtain ⟨-, hroot, hchi, ha⟩ := hGdesc G c.inclusion hG c.isMaximal
  obtain ⟨P, hPsplit, hPtr, -, hbase⟩ := hroot (rootFinset K c.inclusion) c.rootDatum hc.rootDatum
  obtain ⟨b, hb⟩ := hbase c.base
  have hP := hPtr q
  let PH := pairingPullback c.rootDatumH eX eY
  let bH := basePullback c.rootDatumH eX eY c.baseH
  have hPH := hP.pairingPullback c.rootDatumH eX eY
  refine ⟨eX, eY, P, b, PH, bH, heX, heY, hP, hPH, hb, basePullback_support _ _ _ _, hPsplit,
    (hchi c.chi).2 hc.chiDatum, ha c.aData hc.aDatum, fun a => ?_⟩
  have key := (htr W L aL D (E ≃ₐ[F] E) (K ≃ₐ[F] K) (finiteWeilMap F E K q) q
    (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    _ _ _ _ _ _ _ _ P c.rootDatum PH c.rootDatumH eX eY hP hPH b c.base bH c.baseH hb.symm
    (basePullback_support _ _ _ _).symm (fun α => c.weilChi (eX α)) c.weilChi
    (fun _ _ _ => rfl) (c.dualTorus.comp (dualTransport eY)) c.dualTorus (fun _ => rfl)
    c.rootHom c.rootHomH s₀ sH (fun w => dualTransport eY.symm (a w))).1
  simpa only [dualTransport_dualTransport_symm] using key

/-- `QuasiSplitChoiceDescentStatement` follows from `FiniteSplittingDescentStatement`. -/
theorem quasiSplitChoiceDescent_of_finiteSplittingDescent
    (hdesc : FiniteSplittingDescentStatement.{u, u, u}) : QuasiSplitChoiceDescentStatement.{u} :=
  quasiSplitChoiceDescent_of hdesc deltaIIITwoCocycleTransport

/-- **Finite Galois descent of admissible quasi-split choices** (Langlands–Shelstad §§2.5–2.6,
3.5): admissible choices over a separable closure `K` descend to every finite Galois extension
`E ⊆ K` splitting their torus. -/
theorem quasiSplitChoiceDescent : QuasiSplitChoiceDescentStatement.{u} :=
  quasiSplitChoiceDescent_of_finiteSplittingDescent finiteSplittingDescent

end Langlands.Endoscopy.Cover
