import Langlands.Endoscopy.MW.RationalDiagram
import Langlands.Endoscopy.MW.RegularTorusGraphProof
import Langlands.Endoscopy.MW.NormGaloisProof
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction

/-! # Descent of the graph for a strongly regular rational match -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer CentralFibre
open private SpaceNorm.fix_all SpaceNorm.source_calc SpaceNorm.source_conj
  SpaceNorm.target_pair SpaceNorm.target_conj from Langlands.Endoscopy.MW.NormGaloisProof
universe u
attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

namespace SpaceNorm
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
  (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β) (S : EndoscopicSpace N.P α H)
  {ξ : Subgroup.center (SpaceGroup (AlgebraicClosure F) G) →*
    Subgroup.center (SpaceGroup (AlgebraicClosure F) H)}
local notation "Ω" => AlgebraicClosure F
local notation "αk" => Functor.mapIso (baseChange (toAlgebraicClosure F)) α
local notation "ρ" => rationalConjugate F Ω G
local notation "τ" => rationalConjugate F Ω H
local notation "up" => rationalExtend F Ω G

private theorem move_graph {X : Type*} [Group X] (f : MulAut X) (x a c v b : X)
    (hc : x * a * x⁻¹ = c) (hv : f c = v⁻¹ * b * v) :
    v * f x * f a * (v * f x)⁻¹ = b := by
  rw [← hc, map_mul, map_mul, map_inv] at hv
  calc
    _ = v * (f x * f a * (f x)⁻¹) * v⁻¹ := by group
    _ = _ := by rw [hv]; group

variable [CharZero F] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem fixed_graph (hi : Independent N S) (φ : SpaceGroup Ω H ≃ S.Points)
    (hφ : Coordinates N S φ) (hw : N.WeylCompatibility)
    {δ : S.Fixed} {p : rationalPoints G} (hp : Nonempty (RegularModel α p))
    {x : SpaceGroup Ω G} {y : SpaceGroup Ω H} (h : Simultaneous N S δ p x y)
    (a : SpaceGroup Ω G) (b : SpaceGroup Ω H) :
    Transfer.CentralizerNorm.Graph N (φ.symm δ.val) (up p) a b ↔ TorusGraph N x y a b := by
  obtain ⟨e, t, hx, hy⟩ := h
  obtain ⟨f, hf, hcoord⟩ := hφ.1
  obtain ⟨s, hs, ht⟩ := hi e f t
  rw [hs, hf] at hx
  rw [ht] at hy
  have hm : Nonempty (RegularModel αk (up p)) := by
    rw [rationalExtend_eq_baseChangeBasePoint]
    exact hp.some.geometric
  refine regularTorusGraph N hw _ _ hm s x y hx ?_ a b
  apply φ.injective
  rw [(hφ.2.1 y _).2.2, hcoord, hy, φ.apply_symm_apply]

omit [CharZero F] in
private theorem transport_graph (hS : S.IsInduced ξ) (σ : Ω ≃ₐ[F] Ω) (hsq : GaloisSquare N σ)
    {δ : S.Fixed} {p : rationalPoints G} {x : SpaceGroup Ω G} {y : SpaceGroup Ω H}
    (h : Simultaneous N S δ p x y) {a : SpaceGroup Ω G} {b : SpaceGroup Ω H}
    (hg : TorusGraph N x y a b) :
    ∃ x' y', Simultaneous N S δ p x' y' ∧ TorusGraph N x' y' (ρ σ a) (τ σ b) := by
  obtain ⟨v, w, z, hv, hw, d⟩ := hsq
  obtain ⟨e, t, hx, hy⟩ := h
  obtain ⟨s, hs, ht⟩ := d t
  obtain ⟨f, hf, hc⟩ := hS.2.2.1 σ v hv e
  let e₀ : Origins N.P αk := ⟨N.e, (fibre_iff N.P αk N.e).mpr ⟨N.a, N.pinned⟩⟩
  have hm := SpaceNorm.source_calc (rationalPoints.mapEquiv αk) v w (N.sourceT s) (ρ σ e.val)
    f.val hf (SpaceNorm.fix_all e₀ f w hw)
  obtain ⟨u, ha, hb⟩ := hg
  obtain ⟨r, hr, hr'⟩ := d u
  refine ⟨(w * v) * ρ σ x, z * τ σ y, ⟨f, s, ?_, ?_⟩, r,
    move_graph (ρ σ) x a _ _ _ ha hr, move_graph (τ σ) y b _ _ _ hb hr'⟩
  · have he := congrArg (ρ σ) hx
    rw [SpaceNorm.source_conj, map_mul, hs, rationalConjugate_rationalExtend] at he
    rw [TwistedSpace.conj_mul, ← he]
    exact congrArg ((rationalTwist αk).conj (ρ σ x)) hm
  · have he := congrArg (S.descent σ) hy
    rw [SpaceNorm.target_conj N S hS, hS.2.2.2.2.2.1, ht, hc, δ.property] at he
    rw [TwistedSpace.conj_mul, SpaceNorm.target_pair N S hS]
    exact he

private theorem descends (hS : S.IsInduced ξ) (hi : Independent N S) (φ : SpaceGroup Ω H ≃ S.Points)
    (hφ : Coordinates N S φ) (hw : N.WeylCompatibility) (hsq : ∀ σ, GaloisSquare N σ)
    (δ : S.Fixed) (p : rationalPoints G) (hp : Nonempty (RegularModel α p))
    (x : SpaceGroup Ω G) (y : SpaceGroup Ω H) (h : Simultaneous N S δ p x y) :
    GraphDescends N x y := by
  have send (σ : Ω ≃ₐ[F] Ω) (a : SpaceGroup Ω G) (b : SpaceGroup Ω H) (hg : TorusGraph N x y a b) :
      TorusGraph N x y (ρ σ a) (τ σ b) := by
    obtain ⟨x', y', h', hg'⟩ := transport_graph N S hS σ (hsq σ) h hg
    exact (fixed_graph N S hi φ hφ hw hp h _ _).mp ((fixed_graph N S hi φ hφ hw hp h' _ _).mpr hg')
  intro σ a b
  refine ⟨send σ a b, fun hg => ?_⟩
  have he := send σ⁻¹ _ _ hg
  rwa [← rationalConjugate_mul, ← rationalConjugate_mul, inv_mul_cancel,
    rationalConjugate_one, rationalConjugate_one] at he

end SpaceNorm
open SpaceNorm

theorem rationalDiagram : RationalDiagramStatement.{u} := by
  intro F _ _ G H _ _ _ α β N S ξ φ hS hi hφ hw hsq
  have hd := descends N S hS hi φ hφ hw hsq
  have pair (δ : S.Fixed) (p : rationalPoints G) : (δ, p) ∈ D N S ↔
      Nonempty (RegularModel α p) ∧ Diagram N S δ p := by
    constructor
    · rintro ⟨hp, e, t, x, y, hx, hy⟩
      have h : Simultaneous N S δ p x y := ⟨e, t, hx, hy⟩
      exact ⟨hp, x, y, h, hd δ p hp x y h⟩
    · rintro ⟨hp, x, y, ⟨e, t, hx, hy⟩, -⟩
      exact ⟨hp, e, t, x, y, hx, hy⟩
  refine ⟨hd, pair, ?_⟩
  constructor
  · rintro ⟨⟨δ, p⟩, h⟩
    exact ⟨δ, p, (pair δ p).mp h⟩
  · rintro ⟨δ, p, hp, h⟩
    exact ⟨⟨δ, p⟩, (pair δ p).mpr ⟨hp, h⟩⟩

end Langlands.Endoscopy.MW
