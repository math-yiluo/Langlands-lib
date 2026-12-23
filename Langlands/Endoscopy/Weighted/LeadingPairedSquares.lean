import Langlands.Endoscopy.Weighted.LeadingAlignment
import Langlands.Endoscopy.Weighted.FacetApartmentRestriction
import Langlands.Endoscopy.Weighted.FacetLeviSlice
import Langlands.Endoscopy.Weighted.FacetSpecial
import Langlands.Endoscopy.Weighted.LocalModelWeyl
import Langlands.Endoscopy.Weighted.JointAction

/-! # From geometric squares to paired leading centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k]
  {t s : Transport R k} {v₀ : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

/-- Twisting the descent by Weyl elements in a Levi preserves the metric. -/
theorem Transport.Invariant.twist (he : t.Invariant e) (h : S ⊆ R)
    (hw : ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) :
    s.Invariant e where
  weyl := he.weyl
  descent τ v := by
    let a := (t.weight τ).symm.trans (s.weight τ)
    have ha : a ∈ leviWeyl D R := leviWeyl_mono h (hw τ)
    have hmul : s.weight τ = (t.weight τ).trans a := by ext z; simp [a]
    have hw' := he.weyl a ha
      (e.symm (LinearEquiv.congrLeft ℝ ℝ ((t.weight τ).baseChange ℤ ℚ _ _) (e v)))
    rw [e.apply_symm_apply] at hw'
    rw [hmul, LinearEquiv.baseChange_trans]
    exact hw'.trans (he.descent τ v)

variable [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
  {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
  {Z : ToralPoint D (AlgebraicClosure k)}

/-- The residue prime bound suffices on every chart, also over a ground
field of characteristic zero. -/
theorem Chart.weylUnit (C : Chart R P) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : SeparableClosure F) := by
  let ρ : Unit →* D.datum.Aut := 1
  have hk : IsUnit (Nat.card D.datum.weylGroup : k) := by
    apply isUnit_of_dvd_unit _ (hp.jointAction_unit hr ρ)
    exact Nat.cast_dvd_cast (Subgroup.card_dvd_of_le (show D.datum.weylGroup ≤
      jointAction D ρ from le_sup_left))
  apply isUnit_of_dvd_unit (Nat.cast_dvd_cast C.L.weyl_dvd)
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hF : (Nat.card D.datum.weylGroup : F) = 0 :=
    (algebraMap F (SeparableClosure F)).injective (by rw [map_natCast, map_zero]; exact h)
  have hO : (Nat.card D.datum.weylGroup : FML.ringOfIntegers F) = 0 := Subtype.ext hF
  let f := A.residue.toRingHom.comp (IsLocalRing.residue (FML.ringOfIntegers F))
  exact hk.ne_zero (by simpa only [map_natCast, map_zero] using congrArg f hO)

/-- Two squares, with the orbit transporters paired in the new Levis and a
common ambient descent in the changed apartments. -/
structure PairedSquares (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z) where
  u : Transport (remainingRoots R Z) k
  w₀ : ToralPoint D ℚ
  admissible : u.Admissible w₀ 0
  D₀ : Inherited u (S ∩ remainingRoots R Z) W w₀ e P
  D₀' : Inherited u (S ∩ remainingRoots R Z) W w₀ e P'
  L : Inherited.LeadingSquare o D₀
  L' : Inherited.LeadingSquare o' D₀'
  paired : D₀.M.PairedTransporters D₀'.M L.h L'.h
  s : Transport R k
  g : GeometricLie.Points (SeparableClosure F) Y.M.G
  g' : GeometricLie.Points (SeparableClosure F') Y'.M.G
  change : Y.M.PairedTransporters Y'.M g g'
  realizes : (Y.C.rechart (g ≫ Y.i.hom.hom)).Realizes s
  realizes' : (Y'.C.rechart (g' ≫ Y'.i.hom.hom)).Realizes s
  weyl : ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S
  restricts : s.Restricts u (fun _ h => h.1)
  left : (Y.C.rechart (g ≫ Y.i.hom.hom)).Restricts D₀.C (fun _ h => h.1) L.j
  right : (Y'.C.rechart (g' ≫ Y'.i.hom.hom)).Restricts D₀'.C (fun _ h => h.1) L'.j

/-- It suffices to construct paired geometric squares. The orbit measures,
leading lifts, regular stabilizers, discriminants and metric are handled here. -/
theorem leadingCentralizer_of_squares
    (hchart : FacetRechartStatement.{i,x,y,r,u,u'})
    (hsub : LeadingSubsystemStatement.{i,x,y,r,u})
    (hsub' : LeadingSubsystemStatement.{i,x,y,r,u'})
    (hd : LeadingDiscriminantStatement.{i,x,y,u,r})
    (hd' : LeadingDiscriminantStatement.{i,x,y,u',r})
    (hgeom : ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
      {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
      {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
      {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
      {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
      {v₀ : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
      WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
      t.Invariant e → t.Admissible v₀ 0 →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Z : ToralPoint D (AlgebraicClosure k)}, remainingRoots R Z ⊂ R →
    ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
    ∀ (r : Transport R k), o.orbitChart.Realizes r → o'.orbitChart.Realizes r →
      (∀ τ, (t.weight τ).symm.trans (r.weight τ) ∈ leviWeyl D S) → Nonempty (PairedSquares o o')) :
    LeadingCentralizerStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ d N
    hp hr he hbase Y Y' Z h o o' hpair
  obtain ⟨r, h₁, h₂, hw⟩ := hchart hp hr W t Y.words Y'.words Y.realizes Y'.realizes
    Y.sub Y.i Y'.i Y.levi Y'.levi o.g o'.g hpair
  obtain ⟨Q⟩ := hgeom hp hr he hbase h o o' hpair r h₁ h₂ hw
  have hL := Q.L.stabilizer_match hsub hd h₁ (Y.C.weylUnit hp hr)
  have hL' := Q.L'.stabilizer_match hsub' hd' h₂ (Y'.C.weylUnit hp hr)
  exact ⟨Q.u, Q.w₀, Inherited.LeadingSquare.centralized hL, Inherited.LeadingSquare.centralized hL',
    Q.s, Q.g, Q.g', Q.restricts.invariant (he.twist Y.sub Q.weyl), Q.admissible,
    Q.paired, Q.change, Q.restricts, Q.weyl,
    Q.L.aligned Q.left hL hd Q.realizes (Y.levi.maxApartment Y.base.special.maxApartment),
    Q.L'.aligned Q.right hL' hd' Q.realizes' (Y'.levi.maxApartment Y'.base.special.maxApartment)⟩

end Langlands.Endoscopy.Weighted.Facet
