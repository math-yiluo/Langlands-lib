import Langlands.Stabilization.Local.TwistedHaarSchwartz
import Langlands.Stabilization.Local.TwistedHaarEpsilonProof
import Langlands.Stabilization.Local.TwistedEllipticQuotientProof
import Langlands.Stabilization.Local.InducedSpectrumProof

/-! # Returning the spectral expansion to twisted logarithm coordinates -/

noncomputable section
open MeasureTheory
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w
section Transport
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {Λ : AddSubgroup V} {Γ : AddSubgroup W} {κ : Type}

private theorem inverse_projection (full : FullLattice Λ) (e : Γ ≃+ Λ) :
    ∃ P : Projection Λ Γ, ∀ x : Λ, P.onHeights x = e.symm x := by
  obtain ⟨n, b, rfl⟩ := full
  let S := Submodule.span ℤ (Set.range b)
  let a (i : Fin n) : S.toAddSubgroup := ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
  let p := b.constr ℝ (fun i => (e.symm (a i)).val)
  have he (x : V) (hx : x ∈ S) : p x = (e.symm ⟨x, hx⟩).val := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact b.constr_basis ℝ (fun j => (e.symm (a j)).val) i
    | zero =>
      change p 0 = (e.symm 0).val
      rw [map_zero, map_zero]
      rfl
    | add x y hx hy ix iy =>
      change p (x + y) = (e.symm (⟨x, hx⟩ + ⟨y, hy⟩)).val
      rw [map_add, map_add, ix, iy]
      rfl
    | smul c x hx ih =>
      change p (c • x) = (e.symm (c • ⟨x, hx⟩)).val
      rw [map_zsmul, map_zsmul, ih]
      rfl
  refine ⟨⟨p, fun x => ?_⟩, fun x => Subtype.ext (he x x.property)⟩
  rw [he x x.property]
  exact (e.symm x).property

private theorem return_rational (e : Γ ≃+ Λ) (P : Projection Λ Γ)
    (hp : ∀ x, P.onHeights x = e.symm x) {r : κ → V} {g : Torus Λ → ℂ}
    (hg : IsCorootRational r g) : IsCorootRational (P.p ∘ r) (g ∘ P.pull) := by
  obtain ⟨L, hr, f, hf, h⟩ := hg
  let m : ↥Λ × ℂ → ↥Γ × ℂ := fun x => (P.onHeights x.1, x.2)
  refine ⟨L.map m, ?_, f ∘ P.pull, P.pull_regular hf, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h0, i, s, hs, hi⟩ := hr x hx
    refine ⟨?_, i, s, hs, ?_⟩
    · change P.onHeights x.1 ≠ 0
      rw [hp]
      exact fun hh => h0 (e.symm.injective (hh.trans (map_zero e.symm).symm))
    · change P.p x.1 = s • P.p (r i)
      rw [hi, map_smul]
  · intro z hz
    have hd : denominator (L.map m) z = denominator L (P.pull z) := by
      simp only [denominator, List.map_map]
      rfl
    rw [hd] at hz ⊢
    exact h _ hz

private theorem return_series (e : Γ ≃+ Λ) (P : Projection Λ Γ)
    (hp : ∀ x, P.onHeights x = e.symm x) {r : κ → V}
    (c : Γ → ℂ) (d : Λ → ℂ) (hd : ∀ x, d (e x) = c x) :
    (RapidlyDecreasing d → RapidlyDecreasing c) ∧
    ∀ g, IsCorootRational r g → series d = imaginaryRestriction g →
      ∃ g', IsCorootRational (P.p ∘ r) g' ∧ series c = imaginaryRestriction g' := by
  have hx (x : Γ) : P.p (e x) = x.val :=
    congrArg Subtype.val ((hp (e x)).trans (e.symm_apply_apply x))
  constructor
  · intro h l n
    obtain ⟨C, hC⟩ := h (l.comp P.p) n
    exact ⟨C, fun x => by simpa only [LinearMap.comp_apply, hx, hd] using hC (e x)⟩
  · intro g hg he
    refine ⟨g ∘ P.pull, return_rational e P hp hg, ?_⟩
    funext t
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [imaginaryRestriction, Function.comp_apply, P.pull_contour]
    refine Eq.trans ?_ (congrFun he (QuotientAddGroup.mk (l.comp P.p)))
    unfold series
    rw [← e.toEquiv.tsum_eq]
    apply tsum_congr
    intro x
    change phase x (QuotientAddGroup.mk l) * c x =
      phase (e x) (QuotientAddGroup.mk (l.comp P.p)) * d (e x)
    rw [phase_mk, phase_mk, LinearMap.comp_apply, hx, hd]

end Transport

theorem twistedHaarSchwartz : TwistedHaarSchwartzStatement.{v,w} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J hi hj exp cov T Q
  obtain ⟨_, _, E, ident, coord⟩ := twistedHaarEpsilon R B I J hi hj exp cov
  obtain ⟨u, hu⟩ := (twistedEllipticQuotient.{v,w,0} R B I J hi hj exp).2
  let a := HaarLine.testCoord X.D.dg T
  let b := HaarLine.testCoord M.D.dg (twistedHeight M.α).ac
  let lift := b.symm.toLinearMap.comp (u.comp a.toLinearMap)
  have he (f : Q) (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure] :
      (HaarLine.testCoord dm (cuspAlmost M) (E f)).val =
        epsilon C B.coord ((HaarLine.ratio dm M.D.dg)⁻¹ • a f) := by
    have h := coord X.D.dg dm f
    rw [HaarLine.ratio_self, mul_one] at h
    exact h.trans (map_smul (epsilon C B.coord) _ (a f)).symm
  have hl (f : Q) (dm : Measure (rationalPoints M.G)) [dm.IsHaarMeasure] :
      HaarLine.testCoord dm (twistedHeight M.α).ac (lift f) =
        u ((HaarLine.ratio dm M.D.dg)⁻¹ • a f) := by
    rw [HaarLine.testCoord_change M.D.dg dm, map_smul]
    exact congrArg (fun q => (HaarLine.ratio dm M.D.dg)⁻¹ • q) (b.apply_symm_apply (u (a f)))
  refine ⟨E, lift, fun Z hz dm _ => (ident Z hz dm).1, ?_, ?_⟩
  · intro f dm _ g
    dsimp only [g]
    rw [hl, he]
    exact ⟨(hu _).1, (hu _).2.1⟩
  intro V _ _ Λ full e
  obtain ⟨p, hp⟩ := inverse_projection full e
  refine ⟨p.p, fun x => congrArg Subtype.val ((hp (e x)).trans (e.symm_apply_apply x)), ?_⟩
  intro Y hY a' κ r k hk rat f dm _ x g ordinary elliptic π hπ
  obtain ⟨T'⟩ := (Epsilon.heightChange.{0,0,0,0,0,0} orbitalQuotient (chart M) e).1
  have hs := ((hu x).2.2 Y hY full e a' T' r k hk rat π hπ).1
  let W := ((chart M).reindex e).orb
  let q := epsilon C B.coord x
  have hc (ψ : Dist M.tests) (z : HeightImage M.α) :
      classCoefficient W ψ (T'.classes q) (e z) = classCoefficient (sourceChart M) ψ q z :=
    congrArg ψ (T'.component z q)
  have spec : HasSpectrum (sourceChart M) (p.p ∘ r) (π : Set (Dist M.tests)) q := by
    constructor
    · intro ψ hψ
      exact (return_series (r := r) e p hp _ _ (hc ψ)).1 (hs.1 ψ hψ)
    · intro ψ hψ
      obtain ⟨g', hg', hg''⟩ := hs.2 ψ hψ
      exact (return_series (r := r) e p hp _ _ (hc ψ)).2 g' hg' hg''
  refine ⟨(congrArg (HasSpectrum (sourceChart M) (p.p ∘ r) (π : Set (Dist M.tests)))
    (he f dm)).mpr spec, ?_⟩
  have hg : g = u x := hl f dm
  have hq : (sourceChart M).almost.classOf g = q :=
    (congrArg (sourceChart M).almost.classOf hg).trans (hu x).1
  have hspec := (congrArg (HasSpectrum (sourceChart M) (p.p ∘ r) (π : Set (Dist M.tests)))
    hq).mpr spec
  refine ⟨hg.symm ▸ (hu x).2.1, ?_, ?_, ?_⟩
  · intro i hi'
    change (sourceChart M).almost.eval i ((sourceChart M).almost.classOf g) = _
    rw [hq]
    exact ((twistedMeasuredDefect R).2.2 B I J hi hj exp).1.1 x i hi'
  · rintro _ ⟨ψ, hψ, rfl⟩
    erw [← (orbitalClassCoefficient (sourceChart M)).1 ψ g]
    exact hspec.1 ψ hψ
  · intro ψ hψ
    obtain ⟨g', hg', hg''⟩ := hspec.2 ψ hψ
    refine ⟨g', hg', ?_⟩
    unfold spectralFunction
    erw [← (orbitalClassCoefficient (sourceChart M)).1 ψ g]
    exact hg''

end Langlands.Stabilization.Local.Twisted
