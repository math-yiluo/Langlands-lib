import Langlands.Endoscopy.GeometricTransfer.KReferenceSection
import Langlands.Endoscopy.GeometricTransfer.KMatrixTorus
import Langlands.Endoscopy.MW.MatrixTripletProof

/-! # Reference sections from an odd normalizer in a real matrix chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  (T : X.MatrixTorus L)

/-- The centralizer and coordinate conditions on the ambient matrix torus. -/
structure Regular : Prop where
  centralizer : ∀ g ∈ L.dual, (∀ m, T.θ m = m → ∀ z,
    g * T.u (angularPoint m z) = T.u (angularPoint m z) * g) → g ∈ Set.range T.u
  coordinate : ∀ q : ZForm M, ∃ f : ComplexGL L.n → ℂˣ,
    ContinuousOn f (Set.range T.u) ∧ ∀ x, f (T.u x) = x q

/-- An odd normalizer of the torus in the twisted centralizer of the source. -/
structure Odd where
  j : ComplexGL L.n
  mem : (j, ω) ∈ L.group
  action : ∀ x, j * T.u x = T.u (dualMap P.source.τ x) * j
  twist : L.twist * j = j * L.twist

private theorem relation_extension [Module.Free ℤ (Additive B)] (q : ZForm P.r.ker) :
    ∃ t : ZForm M, t.comp P.r.ker.subtype = q := by
  let r := P.r.toAdditive.toIntLinearMap
  obtain ⟨l, hl⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.onto)
  let s : B →* M := l.toAddMonoidHom.toMultiplicative
  have hs : ∀ b, P.r (s b) = b := fun b => DFunLike.congr_fun hl (Additive.ofMul b)
  let p := (MonoidHom.id M / s.comp P.r).codRestrict P.r.ker (by
    intro m; change P.r (m / s (P.r m)) = 1; rw [map_div, hs, div_eq_one])
  refine ⟨q.comp p, MonoidHom.ext fun m => congrArg q ?_⟩
  apply Subtype.ext
  change m.val / s (P.r m.val) = m.val
  rw [show P.r m.val = 1 from m.property, map_one, div_one]

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

/-- Freeness of the character quotient removes the component obstruction. -/
theorem fixed_of_commute [Module.Free ℤ (Additive B)] (H : T.Regular)
    (g : ComplexGL L.n) (hg : g ∈ L.dual)
    (hc : ∀ x, g * T.u x = T.u x * g) (ht : L.twist * g = g * L.twist) :
    g ∈ T.fixed.range := by
  obtain ⟨x, rfl⟩ := H.centralizer g hg (fun _ _ _ => hc _)
  have hx := T.inj (mul_right_cancel ((T.twist x).symm.trans ht))
  refine (T.fixed_range _).mpr ⟨x, rfl, MonoidHom.ext fun q => ?_⟩
  obtain ⟨t, rfl⟩ := relation_extension q
  have he : (t.comp P.r.ker.subtype).comp X.q = t / t.comp T.θ := by
    apply MonoidHom.ext; intro m
    change t (X.q m).val = t m / t (T.θ m)
    rw [T.difference, map_div]
  rw [dualMap_apply, he, map_div, ← dualMap_apply, hx, div_self']; rfl

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData ℝ (AlgebraicClosure ℝ) G}
  {θ : G ≅ G} (C : MW.MatrixChart d MW.realWeilProjection θ) (U : X.MatrixTorus C.L)
  (J : U.Odd)

private theorem even_commute (z : ℂˣ) (g : ComplexGL C.L.n) (hg : g ∈ C.L.dual) :
    C.σ (ι z) * g = g * C.σ (ι z) := by
  rw [C.dual_eq] at hg
  obtain ⟨v, rfl⟩ := hg
  have he : MW.dualWeilAction d MW.realWeilProjection.toMonoidHom (ι z) = 1 := by
    rw [← map_one (MW.dualWeilAction d MW.realWeilProjection.toMonoidHom)]; rfl
  have h := C.weil (ι z) v
  rw [he, mul_inv_eq_iff_eq_mul] at h
  exact h

private theorem section_mem (w : RealWeil) : (C.σ w, w) ∈ C.L.group := by
  rw [C.mem, mul_inv_cancel]; exact Subgroup.one_mem _

omit [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)] in
private theorem swap (z : ℂˣ) : J.j * C.σ (ι z) = C.σ (ι (star z)) * J.j := by
  have hm : J.j * (C.σ ω)⁻¹ ∈ C.L.dual := C.dual_eq.symm ▸ (C.mem _ _).mp J.mem
  have h := even_commute C (star z) _ hm
  rw [← mul_assoc, mul_inv_eq_iff_eq_mul, mul_assoc, ← map_mul, ← RealWeil.j_mul_ofComplex,
    map_mul, mul_assoc, inv_mul_cancel_left] at h
  exact h.symm

/-- Construct the source section when the odd square discrepancy is in the
fixed torus. Its complex-subgroup representative is the chart section. -/
theorem reference (hq : J.j * J.j * (C.σ (ι (-1)))⁻¹ ∈ U.fixed.range) :
    Nonempty (ReferenceSection C.L P.source U.u U.θ) := by
  let a := C.σ.comp RealWeil.ofComplex.toMonoidHom
  obtain ⟨n, hn, hm, ha⟩ := U.lift a J.j (C.continuous.comp RealWeil.ofComplex.continuous)
    (fun z x => even_commute C z _ (U.dual x)) J.action (swap C U J) hq
    (fun w g => (g, w) ∈ C.L.group ∧ C.L.twist * g = g * C.L.twist)
    (fun w v g h hg hh => ⟨C.L.group.mul_mem hg.1 hh.1, (Commute.mul_right hg.2 hh.2).eq⟩)
    (fun x => ⟨U.dual _, U.fixed_twist x⟩)
    (fun z => ⟨section_mem C _, (C.commute _).eq⟩) ⟨J.mem, J.twist⟩
  exact ⟨⟨n, hn, fun w => (hm w).1, ha, fun w => (hm w).2, U.twist⟩⟩

theorem reference_of_free [Module.Free ℤ (Additive B)] (H : U.Regular) (J : U.Odd) :
    Nonempty (ReferenceSection C.L P.source U.u U.θ) := by
  apply reference C U J
  apply U.fixed_of_commute H
  · have h := C.L.group.mul_mem (C.L.group.mul_mem J.mem J.mem)
      (C.L.group.inv_mem (section_mem C (ι (-1))))
    change (_, ω * ω * (ι (-1))⁻¹) ∈ C.L.group at h
    rw [RealWeil.j_sq, mul_inv_cancel] at h
    exact h
  · intro x
    have h : Commute (C.σ (ι (-1))) (U.u x) := even_commute C _ _ (U.dual x)
    have e : dualMap P.source.τ (dualMap P.source.τ x) = x := by
      apply MonoidHom.ext; intro q
      exact congrArg x (MonoidHom.ext fun m => congrArg q (P.source.involutive m))
    rw [mul_assoc, h.inv_left.eq, ← mul_assoc, mul_assoc J.j J.j, J.action, ← mul_assoc,
      J.action, e, mul_assoc, mul_assoc, mul_assoc]
  · have h : Commute C.L.twist J.j := J.twist
    exact ((h.mul_right h).mul_right (C.commute _).inv_right).eq

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
