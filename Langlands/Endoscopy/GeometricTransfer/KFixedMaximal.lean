import Langlands.Endoscopy.GeometricTransfer.KMatrixCentralizer
import Langlands.Endoscopy.GeometricTransfer.KEndoscopicSection

/-! # Maximality of the torus of fixed cocharacters without a saturation assumption -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
open private in_dual centralizes from Langlands.Endoscopy.GeometricTransfer.KEndoscopicSection
open private NormalizingSection.root_constant from Langlands.Endoscopy.GeometricTransfer.KEllipticTorus
local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {E : EndoscopicDatum L α} (T : X.MatrixTorus L)

private def point (m : M) : ComplexDual M :=
  MonoidHom.mk' (fun q : ZForm M => (Units.mk0 (2 : ℂ) (by norm_num)) ^ (q m).toAdd)
    (by intro q r; rw [MonoidHom.mul_apply, toAdd_mul, zpow_add])

variable [Module.Free ℤ (Additive M)]

private theorem point_inj : Function.Injective (point (M := M)) := by
  intro x y h
  apply Additive.ofMul.injective
  apply (Module.Free.chooseBasis ℤ (Additive M)).repr.injective
  ext i
  let q := Contraction.coord M i
  change (q x).toAdd = (q y).toAdd
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  have e := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (DFunLike.congr_fun h q)
  change ‖((↑(Units.mk0 (2 : ℂ) (by norm_num) ^ (q x).toAdd) : ℂ))‖ =
    ‖((↑(Units.mk0 (2 : ℂ) (by norm_num) ^ (q y).toAdd) : ℂ))‖ at e
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] using e

theorem period {n : ℕ} (h : L.twist ^ n = 1) (m : M) : T.θ^[n] m = m := by
  have e (k : ℕ) : L.twist ^ k * T.u (point m) = T.u (point (T.θ^[k] m)) * L.twist ^ k := by
    induction k with
    | zero => rw [pow_zero, one_mul, mul_one]; rfl
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, T.twist, mul_assoc, Function.iterate_succ_apply']
      rfl
  have he := e n
  rw [h, one_mul, mul_one] at he
  exact point_inj (T.inj he.symm)

variable {T}

/-- A connected subset of the twist-fixed points in torus coordinates
through the identity maps trivially to the quotient. -/
theorem Regular.kills_connected (H : T.Regular) {n : ℕ} (hn : 0 < n) (ho : L.twist ^ n = 1)
    {S : Set (ComplexGL L.n)} (hS : IsPreconnected S) (h1 : 1 ∈ S)
    (hs : ∀ g ∈ S, ∃ y, T.u y = g ∧ dualMap T.θ y = y)
    {x : ComplexDual M} (hx : T.u x ∈ S) : dualMap X.q x = 1 := by
  apply MonoidHom.ext
  intro q
  obtain ⟨f, hf, he⟩ := H.coordinate (q.comp X.q)
  have hsub : S ⊆ Set.range T.u := by
    intro g hg; obtain ⟨y, rfl, -⟩ := hs g hg; exact ⟨y, rfl⟩
  have ht (g) (hg : g ∈ S) : f g ^ (2 * n) = 1 := by
    obtain ⟨y, rfl, hy⟩ := hs g hg
    rw [he]
    let C : Characters M := ⟨MonoidHom.id _, fun _ => rfl⟩
    refine C.fixed_torsion T.θ n (T.period ho) (fun _ => rfl) y hy rfl _ ?_
    intro m hm _
    change q (X.q m) = 1
    rw [show X.q m = 1 from (X.fixed_iff T.θ T.difference m).mpr hm, map_one]
  have e := NormalizingSection.root_constant hS f (hf.mono hsub) (2*n) (by positivity) ht hx h1
  rw [he, ← map_one T.u, he] at e
  exact e

variable [Module.Finite ℤ (Additive M)]

theorem AlgebraicRealization.maximal (h : T.AlgebraicRealization) (H : T.Regular)
    {n : ℕ} (hn : 0 < n) (ho : L.twist ^ n = 1)
    (he : ∀ y, E.s * T.u y = T.u (dualMap T.θ y) * E.s)
    (g : ComplexGL L.n) (hg : g ∈ E.dual)
    (hc : ∀ x, g * T.fixed x = T.fixed x * g) : g ∈ T.fixed.range := by
  let S := {v | v ∈ E.dual ∧ ∀ x, v * T.fixed x = T.fixed x * v}
  have hs (v) (hv : v ∈ S) : ∃ y, T.u y = v ∧ dualMap T.θ y = y := by
    obtain ⟨hd, ht⟩ := in_dual hv.1
    have hv' := centralizes H hd hv.2
    obtain ⟨y, rfl⟩ := H.centralizer v hd (fun _ _ _ => hv' _)
    exact ⟨y, rfl, T.inj (mul_right_cancel ((he y).symm.trans ht))⟩
  have hS : IsConnected S := h.centralizer E (T.fixed_mem he)
  have h1 : 1 ∈ S := ⟨E.dual.one_mem, fun _ => by rw [one_mul, mul_one]⟩
  obtain ⟨y, rfl, -⟩ := hs g ⟨hg, hc⟩
  exact (T.fixed_range _).mpr ⟨y, rfl, H.kills_connected hn ho hS.isPreconnected h1 hs ⟨hg, hc⟩⟩

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData ℝ (AlgebraicClosure ℝ) G}
  {θ : G ≅ G} (C : MW.MatrixChart d MW.realWeilProjection θ)

open private section_mem even_commute from Langlands.Endoscopy.GeometricTransfer.KSourceSection

private def twistSection : MatrixSection C.L (fun _ => 1) where
    c := C.σ
    continuous := C.continuous
    mem := section_mem C
    s := C.L.twist
    s_mem := by rw [mul_inv_cancel]; exact C.L.dual.one_mem
    cocycle := fun _ => 1
    isCocycle := ⟨continuous_const, fun _ => (Data.center C.L.toMatrixLGroup).one_mem,
      fun _ _ _ => by simp⟩
    cohomologous := ⟨1, (Data.center C.L.toMatrixLGroup).one_mem, fun _ _ => by simp⟩
    conj := fun w => by rw [one_mul]; exact (C.commute w).eq

/-- The auxiliary datum with twisted element the twist itself and trivial cocycle.
Its dual is the identity component of the twist-fixed subgroup. -/
def referenceDatum : EndoscopicDatum C.L (fun _ => 1) :=
  (twistSection C).datum (by
    obtain ⟨n, hn, ho⟩ := C.finite
    apply semisimple_of_equal_powers C.L.twist 1 hn (by rw [one_pow]; exact ho)
    rw [Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id)

local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable (U : X.MatrixTorus C.L)

/-- It suffices that the odd representative belong to the extension over the
connected twist-fixed subgroup. -/
theorem reference_of_connected (h : U.AlgebraicRealization) (H : U.Regular) (J : U.Odd)
    (hj : (J.j, ω) ∈ (referenceDatum C).group) :
    Nonempty (ReferenceSection C.L P.source U.u U.θ) := by
  apply reference C U J
  obtain ⟨n, hn, ho⟩ := C.finite
  apply h.maximal (E := referenceDatum C) H hn ho U.twist
  · have hm : (C.σ (ι (-1)), ι (-1)) ∈ (referenceDatum C).group :=
      (twistSection C).section_mem _
    have he := (referenceDatum C).group.mul_mem ((referenceDatum C).group.mul_mem hj hj)
      ((referenceDatum C).group.inv_mem hm)
    change (_, ω * ω * (ι (-1))⁻¹) ∈ (referenceDatum C).group at he
    rw [RealWeil.j_sq, mul_inv_cancel] at he
    exact he
  · intro x
    let y := dualMap X.q.ker.subtype x
    change _ * U.u y = U.u y * _
    have hs : Commute (C.σ (ι (-1))) (U.u y) := even_commute C _ _ (U.dual y)
    have e : dualMap P.source.τ (dualMap P.source.τ y) = y := by
      apply MonoidHom.ext; intro q
      exact congrArg y (MonoidHom.ext fun m => congrArg q (P.source.involutive m))
    rw [mul_assoc, hs.inv_left.eq, ← mul_assoc, mul_assoc J.j J.j, J.action, ← mul_assoc,
      J.action, e, mul_assoc, mul_assoc, mul_assoc]

end Langlands.Endoscopy.GeometricTransfer.RealPhase.Presentation.Difference.MatrixTorus
