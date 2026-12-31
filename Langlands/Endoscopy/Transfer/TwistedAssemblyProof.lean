import Langlands.Endoscopy.Transfer.TwistedAssembly
import Langlands.Endoscopy.SimultaneousTransfer.WeilDual

/-! # Proof of the assembly of corrected twisted factors

The relative part combines the Tate pairings of the two splitting classes with the
pairing of the third term on a product of complexes. The absolute part combines
`RawStatement`, `FactorLawsStatement` and `TwistedNormalizationStatement`.

The application of the factor laws uses the same geometric datum with its
torus correspondence as the raw comparison. The construction of the
product pairing uses only the relative terms.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer TwistedTransferFactor Principal Weighted LocalDuality
open scoped SimultaneousTransfer.PointInstances

universe u
set_option backward.isDefEq.respectTransparency false

namespace Assembly

section Product

variable {Γ A B C D W U V Y Z : Type*} [Group Γ] [Group W]
  [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
  [CommGroup U] [CommGroup V] [CommGroup Y] [CommGroup Z]

/-- Componentwise action on a product of groups. -/
private def prodAction (a : Γ →* MulAut A) (b : Γ →* MulAut B) : Γ →* MulAut (A × B) where
  toFun σ := MulEquiv.prodCongr (a σ) (b σ)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' σ τ := by rw [map_mul, map_mul]; rfl

/-- Degreewise product of two complexes. -/
private def prodComplex (a : TorusComplex Γ A B) (b : TorusComplex Γ C D) :
    TorusComplex Γ (A × C) (B × D) where
  act₀ := prodAction a.act₀ b.act₀
  act₁ := prodAction a.act₁ b.act₁
  d := a.d.prodMap b.d
  equivariant σ x := Prod.ext (a.equivariant σ x.1) (b.equivariant σ x.2)
  regular f := a.regular (fun σ => (f σ).1) ∧ b.regular (fun σ => (f σ).2)

private def left (x : (Γ → A × C) × (B × D)) : (Γ → A) × B :=
  (fun σ => (x.1 σ).1, x.2.1)
private def right (x : (Γ → A × C) × (B × D)) : (Γ → C) × D :=
  (fun σ => (x.1 σ).2, x.2.2)
private def join (x : (Γ → A) × B) (y : (Γ → C) × D) : (Γ → A × C) × (B × D) :=
  (fun σ => (x.1 σ, y.1 σ), x.2, y.2)

variable {a : TorusComplex Γ A B} {b : TorusComplex Γ C D}
  {c : TorusComplex W U V} {d : TorusComplex W Y Z}

private theorem left_cycle {x} (h : (prodComplex a b).IsCycle x) : a.IsCycle (left x) :=
  ⟨h.1.1, fun σ τ => congrArg Prod.fst (h.2.1 σ τ), fun σ => congrArg Prod.fst (h.2.2 σ)⟩

private theorem right_cycle {x} (h : (prodComplex a b).IsCycle x) : b.IsCycle (right x) :=
  ⟨h.1.2, fun σ τ => congrArg Prod.snd (h.2.1 σ τ), fun σ => congrArg Prod.snd (h.2.2 σ)⟩

private theorem join_cycle {x y} (h : a.IsCycle x) (k : b.IsCycle y) :
    (prodComplex a b).IsCycle (join x y) :=
  ⟨⟨h.1, k.1⟩, fun σ τ => Prod.ext (h.2.1 σ τ) (k.2.1 σ τ),
    fun σ => Prod.ext (h.2.2 σ) (k.2.2 σ)⟩

/-- Product of two pairings evaluated on the two components. -/
private def product (P : TorusComplex.Pairing a c) (Q : TorusComplex.Pairing b d) :
    TorusComplex.Pairing (prodComplex a b) (prodComplex c d) where
  pair x y := P.pair (left x) (left y) * Q.pair (right x) (right y)
  mul_left x x' y hx hx' hxx hy := by
    exact (congrArg₂ (· * ·)
      (P.mul_left _ _ _ (left_cycle hx) (left_cycle hx') (left_cycle hxx) (left_cycle hy))
      (Q.mul_left _ _ _ (right_cycle hx) (right_cycle hx') (right_cycle hxx) (right_cycle hy))).trans
        (mul_mul_mul_comm _ _ _ _)
  mul_right x y y' hx hy hy' hyy := by
    exact (congrArg₂ (· * ·)
      (P.mul_right _ _ _ (left_cycle hx) (left_cycle hy) (left_cycle hy') (left_cycle hyy))
      (Q.mul_right _ _ _ (right_cycle hx) (right_cycle hy) (right_cycle hy') (right_cycle hyy))).trans
        (mul_mul_mul_comm _ _ _ _)
  change_left x y t hx hy h := congrArg₂ (· * ·)
    (P.change_left _ _ t.1 (left_cycle hx) (left_cycle hy) (left_cycle h))
    (Q.change_left _ _ t.2 (right_cycle hx) (right_cycle hy) (right_cycle h))
  change_right x y t hx hy h := congrArg₂ (· * ·)
    (P.change_right _ _ t.1 (left_cycle hx) (left_cycle hy) (left_cycle h))
    (Q.change_right _ _ t.2 (right_cycle hx) (right_cycle hy) (right_cycle h))

/-- Pointwise inverse of a pairing. -/
private def inverse (P : TorusComplex.Pairing a c) : TorusComplex.Pairing a c where
  pair x y := (P.pair x y)⁻¹
  mul_left x x' y hx hx' hxx hy := by rw [P.mul_left _ _ _ hx hx' hxx hy, mul_inv]
  mul_right x y y' hx hy hy' hyy := by rw [P.mul_right _ _ _ hx hy hy' hyy, mul_inv]
  change_left x y t hx hy h := congrArg Inv.inv (P.change_left x y t hx hy h)
  change_right x y t hx hy h := congrArg Inv.inv (P.change_right x y t hx hy h)

end Product

section Splitting
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

local notation "K" => AlgebraicClosure F

/-- The splitting value is a value of the Tate class pairing on cycles. -/
private theorem tate_cycle (s : SplittingTerm F) :
    ∃ x y, (torusClasses (GaloisSide F) (affinePoints s.T.toGrp (CommAlgCat.of F K))).IsCycle x ∧
      (TorusComplex.points (torusWeilAction s.T)).IsCycle y ∧
      (tateClassPairing F K s.T s.torus (torusWeilAction s.T)
        (fun b => (weil_fixed_iff s.T s.torus b).mp)).pair x y = s.value := by
  classical
  obtain ⟨z, hz, hclass⟩ := s.invariant.property
  let x := (z.val, (1 : PUnit.{1}))
  let y := ((1 : WeilSide F → PUnit.{1}), s.κ.val)
  have hx : (torusClasses (GaloisSide F) (affinePoints s.T.toGrp (CommAlgCat.of F K))).IsCycle x :=
    ⟨hz, z.property, fun _ => Subsingleton.elim _ _⟩
  have hy : (TorusComplex.points (torusWeilAction s.T)).IsCycle y := by
    refine ⟨IsLocallyConstant.const 1, fun _ _ => Subsingleton.elim _ _, fun w => ?_⟩
    change 1 = s.κ.val⁻¹ * torusWeilAction s.T w s.κ.val
    rw [(weil_fixed_iff s.T s.torus _).mpr s.κ.property w]
    exact (inv_mul_cancel s.κ.val).symm
  refine ⟨x, y, hx, hy, ?_⟩
  let h := fun b => (weil_fixed_iff s.T s.torus b).mp
  change (if ha : (torusClasses (GaloisSide F) (affinePoints s.T.toGrp (CommAlgCat.of F K))).IsCycle x then
    if hb : (TorusComplex.points (torusWeilAction s.T)).IsCycle y then
      descendedTate F K s.T s.torus (ClassPairing.dualPoint h hb) (ClassPairing.cohomology ha)
    else 1 else 1) = s.value
  have hc : ClassPairing.cohomology hx = s.invariant := Subtype.ext hclass
  have hd : ClassPairing.dualPoint h hy = s.κ := rfl
  rw [dite_eq_left hx, dite_eq_left hy, hc, hd, descendedTate_eq_iff]
  exact (TransferFactor.existsUnique_hasTorusValue F K s.T s.torus s.κ s.invariant).choose_spec.1

private def tate (s : SplittingTerm F) :=
  tateClassPairing F K s.T s.torus (torusWeilAction s.T)
    (fun b => (weil_fixed_iff s.T s.torus b).mp)

/-- One pairing term whose value is the ratio of splitting values times the third term. -/
private theorem combine (s t : SplittingTerm F) (c : PairingTerm F) :
    ∃ p : PairingTerm F, p.pairing.pair p.geometric p.dual =
      s.value / t.value * c.pairing.pair c.geometric c.dual := by
  obtain ⟨x, y, hx, hy, hs⟩ := tate_cycle s
  obtain ⟨x', y', hx', hy', ht⟩ := tate_cycle t
  let p : PairingTerm F := {
    U := _
    S := _
    Sdual := _
    Udual := _
    X := _
    Y := _
    pairing := product (product (tate s) (inverse (tate t))) c.pairing
    geometric := join (join x x') c.geometric
    dual := join (join y y') c.dual
    geometric_cycle := join_cycle (join_cycle hx hx') c.geometric_cycle
    dual_cycle := join_cycle (join_cycle hy hy') c.dual_cycle }
  refine ⟨p, ?_⟩
  rw [div_eq_mul_inv, ← hs, ← ht]
  rfl

/-- The relative bifactor for either corrected convention. -/
private theorem assemble {P : Type u} (R : RelativeTerms F P) (n : Convention) :
    ∃ B : Bifactor F P, (∀ x, B.roots x = conventionRoots n (R.data.roots x)) ∧
      (∀ x y, B.relative x y = R.relative n x y) := by
  choose p hp using fun x y => combine (R.splitting x) (R.splitting y) (R.data.cycles x y)
  cases n with
  | prime =>
    refine ⟨⟨R.data.roots, p⟩, fun _ => rfl, fun x y => ?_⟩
    change R.II x * (R.II y)⁻¹ * ((p x y).pairing.pair (p x y).geometric (p x y).dual)⁻¹ =
      ((R.splitting x).value / (R.splitting y).value * R.III x y)⁻¹ * (R.II x / R.II y)
    rw [hp, ← div_eq_mul_inv (R.II x) (R.II y)]
    exact mul_comm _ _
  | renormalized =>
    let q := fun x y => { p x y with pairing := inverse (p x y).pairing }
    have hII (r : RootProduct F) : (conventionRoots .renormalized r).deltaII = r.deltaII⁻¹ := by
      unfold RootProduct.deltaII
      rw [← Finset.prod_inv_distrib]
      rfl
    refine ⟨⟨fun x => conventionRoots .renormalized (R.data.roots x), q⟩, fun _ => rfl,
      fun x y => ?_⟩
    change (conventionRoots .renormalized (R.data.roots x)).deltaII *
        (conventionRoots .renormalized (R.data.roots y)).deltaII⁻¹ *
        ((p x y).pairing.pair (p x y).geometric (p x y).dual)⁻¹⁻¹ =
      (R.splitting x).value / (R.splitting y).value * (R.II x / R.II y)⁻¹ * R.III x y
    rw [inv_inv, hII, hII, hp]
    unfold RelativeTerms.II RelativeTerms.III
    simp only [div_eq_mul_inv, mul_inv]
    ac_rfl

end Splitting
end Assembly

/-- Proof of `TwistedAssemblyStatement`. -/
theorem twistedAssembly : TwistedAssemblyStatement.{u} := by
  refine ⟨fun R n => Assembly.assemble R n, ?_⟩
  intro hraw hlaws hnorm F _ _ _ _ _ G H J _ _ _ _ _ _ _ α θ φ N E M X L ho hn n D S hω hχ
  let R := X.relativeTerms
  obtain ⟨B, hroot, hB⟩ := Assembly.assemble R n
  have hr := hraw N E M.reductive M.finiteOrder R n
  have hl := ((hlaws M X L ho n).2.2 hn).2.1 D S hω hχ
  have h := hnorm G H J α θ φ N D E S R n
  have lift (Δ) (hΔ : IsRaw N E M.reductive M.finiteOrder R n Δ) :
      ∃ A : Factors N D S, A.relative = B ∧ rawFactor A = Δ := by
    obtain ⟨b, ⟨hb, hcoeff⟩, _⟩ := (hr.2.2.1 Δ).mp hΔ
    obtain ⟨A, he, _, hA⟩ := h.1 B hB b hb (hl b hb) 1
    exact ⟨A, he, hA.trans hcoeff.symm⟩
  have raw (A : Factors N D S) (he : A.relative = B) :
      IsRaw N E M.reductive M.finiteOrder R n (rawFactor A) :=
    (h.2 A).1.mpr (he.symm ▸ (show RelativeAgreement B R n from hB))
  refine ⟨B, hroot, hB, ?_, fun Δ => ⟨?_, ?_⟩⟩
  · rw [hr.2.2.2.1]
    constructor
    · rintro ⟨Δ, hΔ⟩
      obtain ⟨A, he, _⟩ := lift Δ hΔ
      exact ⟨A, he⟩
    · rintro ⟨A, he⟩
      exact ⟨_, raw A he⟩
  · intro hΔ
    obtain ⟨A, he, ha⟩ := lift Δ hΔ
    exact ⟨A, he, ha, fun f g => by rw [← ha]; rfl⟩
  · rintro ⟨A, he, rfl, _⟩
    exact raw A he

end Langlands.Endoscopy.Transfer
