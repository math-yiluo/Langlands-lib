import Langlands.Endoscopy.Weighted.FacetPairedNormalizer
import Langlands.Endoscopy.Weighted.FacetOriginMoveHeight
import Langlands.Endoscopy.Weighted.FacetOriginPairedGalois

/-! # Shifted coboundaries of paired transporters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {t : Transport R k} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

namespace Chart

/-- The power used to trivialize a tame graded line has coefficient one. -/
private theorem power_reduction (P : TameGrading B) {s : ℚ} (hs : ¬ ringChar k ∣ s.den) :
    ∃ x : P.graded.piece s, x.val.val = B.power s hs ∧ P.graded.reduce s x = 1 := by
  let a : B.tameField := ⟨B.power s hs, B.power_mem s hs⟩
  have ha : P.graded.val a = s :=
    WithTop.map_injective (Rat.cast_injective (α := ℝ))
      ((P.val_eq a).trans (B.addValuation_power s hs))
  let x : P.graded.piece s := ⟨a, (P.graded.mem_piece _ _).mpr ha.ge⟩
  refine ⟨x, rfl, ?_⟩
  obtain ⟨hx, he⟩ := P.reduce_eq s hs x
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← he, map_one B.residue.symm, map_one (fixedFieldResidueInclusion F)]
  have h : (⟨x.val.val / B.power s hs, hx⟩ : sepClosureIntegers F) = 1 :=
    Subtype.ext (div_self (B.power_ne_zero s hs))
  exact (congrArg (IsLocalRing.residue (sepClosureIntegers F)) h).trans (map_one _)

theorem PowerShift.matched {H : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {H' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'}
    (hh : C.PowerShift v H) (hh' : E.PowerShift v H') : C.MatchedTorus E H H' := by
  intro χ
  obtain ⟨hs, e⟩ := hh χ
  obtain ⟨hs', e'⟩ := hh' χ
  obtain ⟨x, ex, rx⟩ := power_reduction P hs
  obtain ⟨y, ey, ry⟩ := power_reduction Q hs'
  exact ⟨x.val, y.val, e.trans ex.symm, e'.trans ey.symm,
    SameGradedTerm.of_nonzero one_ne_zero rx ry⟩

/-- Applying two realizations of the same tame operator preserves the matching
of characters, after the common change of weight. -/
theorem MatchedTorus.galois {H : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {H' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'}
    (hh : C.MatchedTorus E H H') (ht : C.Realizes t) (ht' : E.Realizes t)
    {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/L)}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') :
    ∃ T T', σ • C.point H = C.point T ∧ σ' • E.point H' = E.point T' ∧
      C.MatchedTorus E T T' := by
  obtain ⟨T, he, hc⟩ := ht.torus τ σ hσ H
  obtain ⟨T', he', hc'⟩ := ht'.torus τ σ' hσ' H'
  refine ⟨T, T', he, he', fun ψ => ?_⟩
  obtain ⟨χ, rfl⟩ := (t.weight τ).surjective ψ
  have e : Units.map σ.toAlgHom.toMonoidHom (Lie.characterValue (C.L.weight χ) H) =
      Lie.characterValue (C.L.weight (t.weight τ χ)) T := Units.ext (hc χ)
  have e' : Units.map σ'.toAlgHom.toMonoidHom (Lie.characterValue (E.L.weight χ) H') =
      Lie.characterValue (E.L.weight (t.weight τ χ)) T' := Units.ext (hc' χ)
  rw [← e, ← e']
  exact (hh χ).galois hσ hσ'

/-- Wild inertia has the same tame action as the identity, and fixes the
chosen power for each character. -/
theorem PowerShift.wild_fixed {H : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.PowerShift v H) (ht : C.Realizes t) {σ : Gal(K/F)}
    (hσ : σ ∈ B.tameField.fixingSubgroup) : σ • C.point H = C.point H := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B 1
  have hτσ : τ.RealizedBy B σ := by
    obtain ⟨ρ, hρ, eρ⟩ := hτ
    exact ⟨ρ, hρ, fun x => (hσ x.val x.property).trans (eρ x)⟩
  obtain ⟨T, et, ct⟩ := ht.torus τ σ hτσ H
  obtain ⟨U, eu, cu⟩ := ht.torus τ 1 hτ H
  rw [one_smul] at eu
  refine et.trans (Eq.trans (congrArg C.point ?_) eu.symm)
  apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
  obtain ⟨φ, rfl⟩ := (t.weight τ).surjective χ
  obtain ⟨hφ, eφ⟩ := hh φ
  apply Units.ext
  refine (ct φ).symm.trans (Eq.trans ?_ (cu φ))
  rw [eφ]
  exact hσ _ (B.power_mem _ _)

private theorem point_inv_eq (C : Chart R P)
    (J : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.point J⁻¹ = (C.point J)⁻¹ := by
  change C.pinningToChart (J⁻¹ ≫ C.p.toSplitPinning.inclusion.hom.hom) = _
  rw [GrpObj.inv_comp, map_inv]
  rfl

private theorem shifted_coboundary {H J T : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {σ : Gal(K/F)} (e : σ • C.point (J⁻¹ * H) = C.point T)
    (G : GeometricLie.Points K C.G) :
    let a := G * (C.point J)⁻¹ * C.point H
    C.point H * (a⁻¹ * (σ • a)) * (C.point H)⁻¹ =
      C.point J * (G⁻¹ * (σ • G)) * C.point (T * H⁻¹) := by
  dsimp only
  rw [C.point_mul, point_inv_eq, ← e, C.point_mul, point_inv_eq,
    smul_mul', smul_mul', smul_mul', smul_inv']
  group

end Chart

variable {Z : SplitChart R k} {w : Words W} {N : ℕ}

/-- Origin models comparing the shifted coboundaries of all paired transporters.
The translation on the second side is fixed by wild inertia. -/
theorem pairedCoboundary (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy w) (hE : E.NormalizedBy w) (hZ : Z.NormalizedBy w)
    (ht : C.Realizes t) (ht' : E.Realizes t) :
    ∃ (U : C.OriginModel Z) (V : E.OriginModel Z),
    ∀ {S : Set D.I} {M : Chart S P} {M' : Chart S Q} {h : S ⊆ R} {i : M.G ⟶ C.G} {j : M'.G ⟶ E.G},
      C.Restricts M h i → E.Restricts M' h j →
    ∀ {g : GeometricLie.Points K M.G} {g' : GeometricLie.Points K' M'.G},
      M.PairedTransporters M' g g' →
    ∀ {v w₀ : ToralPoint D ℚ} {H H' J J'},
      C.PowerShift v H → E.PowerShift v H' → C.PowerShift w₀ J → E.PowerShift w₀ J' →
      let a := (g ≫ i.hom.hom) * (C.point J)⁻¹ * C.point H
      let a' := (g' ≫ j.hom.hom) * (E.point J')⁻¹ * E.point H'
      (∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L)),
        τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∀ d : U.model.integralSections,
        U.model.integralPointMap d =
          sectionsEquiv C.G (C.point H * (a⁻¹ * (σ • a)) * (C.point H)⁻¹) →
        ∃ d' : V.model.integralSections, V.model.integralPointMap d' =
          sectionsEquiv E.G (E.point H' * (a'⁻¹ * (σ' • a')) * (E.point H')⁻¹) ∧
          V.reduce d' = U.reduce d) ∧
      ∀ σ' ∈ B'.tameField.fixingSubgroup, σ' • a' = a' := by
  obtain ⟨U, V, transfer⟩ := pairedNormalizer hp hr hC hE hZ
  refine ⟨U, V, ?_⟩
  intro S M M' h i j hi hj g g' hg v w₀ H H' J J' hh hh' hj₀ hj₀'
  dsimp only
  constructor
  · intro τ σ σ' hσ hσ' d hd
    have hH := hh.matched hh'
    have hJ := hj₀.matched hj₀'
    obtain ⟨T, T', e, e', hT⟩ := (hJ.inv.mul hH).galois ht ht' hσ hσ'
    rw [Chart.shifted_coboundary e] at hd
    obtain ⟨d', hd', he⟩ := transfer hi hj hg hσ hσ' hJ (hT.mul hH.inv) (d := d)
      ((MulEquiv.symm_apply_eq (sectionsEquiv C.G)).mpr hd)
    refine ⟨d', ?_, he⟩
    rw [Chart.shifted_coboundary e']
    exact (MulEquiv.symm_apply_eq (sectionsEquiv E.G)).mp hd'
  · intro σ' hσ'
    rw [smul_mul', smul_mul', smul_inv', ← Chart.Restricts.galois_comp,
      hg.2.1 σ' hσ', hj₀'.wild_fixed ht' hσ', hh'.wild_fixed ht' hσ']

end Langlands.Endoscopy.Weighted.Facet
