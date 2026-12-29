import Langlands.Stabilization.Geometric.UnipotentRawLifts
import Langlands.Stabilization.Geometric.UnipotentRawProjectionProof
import Langlands.Stabilization.Geometric.RationalUnipotentRatioProof
import Langlands.Stabilization.Geometric.UnipotentMeasureCoordinatesProof

/-! # Measured rational unipotent lifts of the elliptic vector -/

open Filter Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {χ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests χ S} {D : DistributionBasis χ S T}

private theorem transportRatio {p : RationalOrbit χ S} {m : OrbitalLift.QuotientMeasure p.heightPoint}
    {r : ℂˣ} {j : G.Indices S} {y : Z.domain S j} (b : RationalOrbit χ S)
    (hy : (⟨j, y.val⟩ : G.Points S) = ⟨G.indices S b.i, b.heightPoint.val⟩)
    (hc : b.orbitalClass = p.orbitalClass) (n : OrbitalLift.QuotientMeasure y)
    (hn : HEq n.ν m.ν) (hr : D.OrbitalRatio p.orbitalClass n r) :
    ∃ n' : OrbitalLift.QuotientMeasure b.heightPoint, HEq n'.ν m.ν ∧ b.HasOrbitalRatio D n' r := by
  obtain ⟨hj, hx⟩ := Sigma.mk.inj hy
  subst j
  have h : y = b.heightPoint := Subtype.ext (eq_of_heq hx)
  subst y
  refine ⟨n, hn, ?_⟩
  unfold RationalOrbit.HasOrbitalRatio
  rwa [hc]

private theorem normalizeMeasured (K : ∀ i, Levels (G.component i).G)
    (hK : ∀ i, HyperspecialOutside S (K i)) (hχ : χ.TrivialOnBoundedOutside S)
    (p : RationalOrbit χ S) (hp : D.orbital p.orbitalClass ∈ D.Γunip)
    (m : OrbitalLift.QuotientMeasure p.heightPoint) (r : ℂˣ) (hm : p.HasOrbitalRatio D m r) :
    ∃ b : RationalOrbit χ S, b.s = 1 ∧
      (⟨b.i, b.x⟩ : Σ i, (G.component i).points) = ⟨p.i, p.s⁻¹ * p.x⟩ ∧
      b.orbitalClass = p.orbitalClass ∧
      ∃ n : OrbitalLift.QuotientMeasure b.heightPoint, HEq n.ν m.ν ∧ b.HasOrbitalRatio D n r := by
  obtain ⟨b, hb, hx, hc, _⟩ := (unipotentClass D K hK p hp).2.2.2.2.2.2.2
  have hclass := D.orbital.injective hc
  refine ⟨b, hb, hx, hclass, ?_⟩
  obtain ⟨_, y, hy, ⟨n, hn⟩, h⟩ := rationalUnipotentRatio D p (hK _) hχ hp m
  refine transportRatio b ?_ hclass n hn (((h n hn).2 r).mp hm)
  rw [hy]
  exact congrArg (fun a : Σ i, (G.component i).points =>
    (⟨G.indices S a.1, G.rationalAt S a.1 a.2⟩ : G.Points S)) hx.symm

private theorem pureLifts (K : ∀ i, Levels (G.component i).G)
    (hK : ∀ i, HyperspecialOutside S (K i)) (hχ : χ.TrivialOnBoundedOutside S)
    (hex : ∀ e ∈ D.ΓellUnip, ∃ p : RationalOrbit χ S, D.orbital p.orbitalClass = e ∧
      ∃ m r, p.HasOrbitalRatio D m r) {B : Type t} (E : B ≃ ↥(G.rationalUnipotentLabels S)) :
    ∃ P : D.UnipotentLifts B,
      ∀ x, (P.rep x).s = 1 ∧ (G.component (P.rep x).i).Unipotent (P.rep x).x ∧
        (E x).val = (P.rep x).unipotentFactorClass := by
  obtain ⟨H, hH⟩ := (unipotentLabelEquivalence D).2 K hK
  have aux (x : B) : ∃ b : RationalOrbit χ S, b.s = 1 ∧
      D.orbital b.orbitalClass ∈ D.Γunip ∧ (E x).val = b.unipotentFactorClass ∧
      ∃ m r, b.HasOrbitalRatio D m r := by
    let e := H.symm (E x)
    obtain ⟨p, hp, m, r, hm⟩ := hex e.val e.property
    have hu : D.orbital p.orbitalClass ∈ D.Γunip := hp ▸ e.property.2
    obtain ⟨b, hb, _, hc, n, _, hn⟩ := normalizeMeasured K hK hχ p hu m r hm
    refine ⟨b, hb, by rw [hc]; exact hu, ?_, n, r, hn⟩
    exact (congrArg Subtype.val (H.apply_symm_apply (E x))).symm.trans
      ((hH e).2 b (by rw [hc]; exact hp))
  choose b hb hu hE h using aux
  choose n r hn using h
  refine ⟨⟨b, hu, n, r, hn⟩, fun x => ⟨hb x, ?_, hE x⟩⟩
  change (G.component (b x).i).Unipotent (b x).x
  obtain ⟨u, h, _, he⟩ := (b x).jordan.2
  rwa [he, hb x, one_mul]

theorem unipotentRawLifts : UnipotentRawLiftsStatement.{u,v,w,r,t} := by
  intro F _ _ G S K hS hK hle hf Q q χ T D a C hχ hC hp
  obtain ⟨hiff, h⟩ := unipotentRawProjection.{u,v,w,r,t} K hS hK hle hf q D a C
  obtain ⟨hall, hproj⟩ := h hC hp
  constructor
  · intro p hu m r hm
    obtain ⟨b, hb, hx, hc, n, hn, hr⟩ := normalizeMeasured K hK hχ p hu m r hm
    refine ⟨b, hb, hx, hc, n, hn, hr, ?_⟩
    have hval := ((hiff _ hu).mp (hall _ hu)).2.2
    exact mul_right_cancel₀ r.ne_zero
      ((hval b (congrArg D.orbital hc) n r hr).symm.trans (hval p rfl m r hm))
  · intro B _ E
    obtain ⟨P, hP⟩ := pureLifts (D := D) K hK hχ
      (fun e he => ((hiff e he.2).mp (hall e he.2)).1 he.1) E
    refine ⟨P, hP, fun p hpart c => ?_⟩
    exact ((unipotentMeasureCoordinates P c p hpart).2 C).trans
      (hproj P E (fun x => (hP x).2.2) c)

end Langlands.Stabilization.Geometric
