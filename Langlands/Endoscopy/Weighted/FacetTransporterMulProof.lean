import Langlands.Endoscopy.Weighted.FacetTransporterMul
import Langlands.Endoscopy.Weighted.FacetRootLiftScaling
import Langlands.Endoscopy.Weighted.TameGradingProduct
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Paired transporters compose -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Graded

variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

theorem SameGradedTerm.pow {x : B.tameField} {y : B'.tameField}
    (h : SameGradedTerm P.graded Q.graded x y) (n : ℕ) :
    SameGradedTerm P.graded Q.graded (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using SameGradedTerm.one
  | succ n ih => simpa only [pow_succ] using SameGradedTerm.mul ih h

theorem SameGradedTerm.zpow {x : B.tameField} {y : B'.tameField}
    (h : SameGradedTerm P.graded Q.graded x y) (n : ℤ) :
    SameGradedTerm P.graded Q.graded (x ^ n) (y ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using SameGradedTerm.pow h n
  | negSucc n =>
    simpa only [zpow_negSucc] using SameGradedTerm.inv (SameGradedTerm.pow h (n + 1))

theorem SameGradedTerm.div {x x' : B.tameField} {y y' : B'.tameField}
    (h : SameGradedTerm P.graded Q.graded x y) (h' : SameGradedTerm P.graded Q.graded x' y') :
    SameGradedTerm P.graded Q.graded (x / x') (y / y') := by
  simpa only [div_eq_mul_inv] using SameGradedTerm.mul h (SameGradedTerm.inv h')

end Graded

/-- Conjugating a product of a list by `g⁻¹` conjugates each factor. -/
theorem conj_list_prod {G : Type*} [Group G] {α : Type*} (g : G) (l : List α) (f : α → G) :
    g⁻¹ * (l.map f).prod * g = (l.map fun a => g⁻¹ * f a * g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    group

namespace Chart

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  (C : Chart S P) (E : Chart S Q)

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

/-- The torus points of a chart are multiplicative. -/
theorem point_mul (s t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    C.point (s * t) = C.point s * C.point t := by
  unfold point
  rw [MonObj.mul_comp, map_mul]
  group

/-- Torus points of the two charts whose character values lie in the tame fields and
have the same graded terms. -/
def TamePairedTori (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') : Prop :=
  ∀ χ : D.X, ∃ (x : B.tameField) (y : B'.tameField),
    (Lie.characterValue (C.L.weight χ) t).val = x.val ∧
    (Lie.characterValue (E.L.weight χ) t').val = y.val ∧
    SameGradedTerm P.graded Q.graded x y

/-- Rank-one lifts of a root in the two charts whose scalars lie in the tame fields and
have the same graded terms. -/
def TamePairedLifts (a : S) (n : GeometricLie.Points K C.G)
    (n' : GeometricLie.Points K' E.G) : Prop :=
  ∃ (c : Kˣ) (c' : K'ˣ) (x : B.tameField) (y : B'.tameField),
    C.IsRootLift a c n ∧ E.IsRootLift a c' n' ∧
    c.val = x.val ∧ c'.val = y.val ∧ SameGradedTerm P.graded Q.graded x y

/-- A pair of elements that are a paired torus point followed by one word of paired
rank-one lifts, with a single lift for each root. This is the form of the coboundaries
in `Chart.PairedTransporters`. -/
def PairedWords (u : GeometricLie.Points K C.G) (u' : GeometricLie.Points K' E.G) : Prop :=
  ∃ (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') (l : List S)
      (n : S → GeometricLie.Points K C.G) (n' : S → GeometricLie.Points K' E.G),
    u = C.point t * (l.map n).prod ∧ u' = E.point t' * (l.map n').prod ∧
    (∀ a ∈ l, C.TamePairedLifts E a (n a) (n' a)) ∧ C.TamePairedTori E t t'

variable {C E}

theorem TamePairedTori.mul {s t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {s' t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'}
    (hs : C.TamePairedTori E s s') (ht : C.TamePairedTori E t t') :
    C.TamePairedTori E (s * t) (s' * t') := by
  intro χ
  obtain ⟨x₁, y₁, hx₁, hy₁, h₁⟩ := hs χ
  obtain ⟨x₂, y₂, hx₂, hy₂, h₂⟩ := ht χ
  refine ⟨x₁ * x₂, y₁ * y₂, ?_, ?_, SameGradedTerm.mul h₁ h₂⟩
  · rw [GroupScheme.CocharacterDatum.characterValue_mul, Units.val_mul, hx₁, hx₂]
    rfl
  · rw [GroupScheme.CocharacterDatum.characterValue_mul, Units.val_mul, hy₁, hy₂]
    rfl

/-- A paired lift moves a paired torus point past itself, reflecting it. -/
theorem TamePairedLifts.reflect {a : S} {m : GeometricLie.Points K C.G}
    {m' : GeometricLie.Points K' E.G} (hm : C.TamePairedLifts E a m m')
    {s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {s' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} (hs : C.TamePairedTori E s s') :
    ∃ (s₁ : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (s₁' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'),
      m * C.point s = C.point s₁ * m ∧ m' * E.point s' = E.point s₁' * m' ∧
      C.TamePairedTori E s₁ s₁' := by
  obtain ⟨c, c', -, -, hc, hc', -⟩ := hm
  obtain ⟨s₁, e₁, h₁⟩ := rootLiftReflection C a c m hc s
  obtain ⟨s₁', e₁', h₁'⟩ := rootLiftReflection E a c' m' hc' s'
  refine ⟨s₁, s₁', ?_, ?_, fun χ => ?_⟩
  · rw [← e₁, inv_mul_cancel_right]
  · rw [← e₁', inv_mul_cancel_right]
  · obtain ⟨x, y, hx, hy, hxy⟩ := hs (D.datum.reflection a χ)
    exact ⟨x, y, by rw [h₁]; exact hx, by rw [h₁']; exact hy, hxy⟩

theorem tame_coe_zpow {B : TameFrame A} (x : B.tameField) (e : ℤ) :
    ((x ^ e : B.tameField) : K) = (x : K) ^ e :=
  map_zpow₀ B.tameField.val x e

/-- Two paired lifts of one root differ by a paired torus point. -/
theorem TamePairedLifts.scale {a : S} {m n : GeometricLie.Points K C.G}
    {m' n' : GeometricLie.Points K' E.G} (hm : C.TamePairedLifts E a m m')
    (hn : C.TamePairedLifts E a n n') :
    ∃ (r : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (r' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'),
      m = C.point r * n ∧ m' = E.point r' * n' ∧ C.TamePairedTori E r r' := by
  obtain ⟨c, c', x, y, hc, hc', hcx, hcy, hxy⟩ := hm
  obtain ⟨d, d', u, v, hd, hd', hdu, hdv, huv⟩ := hn
  obtain ⟨r, er, hr⟩ := rootLiftScaling C a d c n m hd hc
  obtain ⟨r', er', hr'⟩ := rootLiftScaling E a d' c' n' m' hd' hc'
  refine ⟨r, r', er, er', fun χ => ⟨(u / x) ^ (D.datum.toLinearMap χ (D.datum.coroot a)),
    (v / y) ^ (D.datum.toLinearMap χ (D.datum.coroot a)), ?_, ?_, SameGradedTerm.zpow (SameGradedTerm.div huv hxy) _⟩⟩
  · rw [hr, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, hdu, hcx]
    exact (tame_coe_zpow (u / x) _).symm
  · rw [hr', Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, hdv, hcy]
    exact (tame_coe_zpow (v / y) _).symm

/-- Prepending a paired lift to a paired word gives a paired word. -/
theorem TamePairedLifts.cons {a : S} {m : GeometricLie.Points K C.G}
    {m' : GeometricLie.Points K' E.G} (hm : C.TamePairedLifts E a m m')
    {s : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {s' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} {l : List S}
    {n : S → GeometricLie.Points K C.G} {n' : S → GeometricLie.Points K' E.G}
    (hn : ∀ b ∈ l, C.TamePairedLifts E b (n b) (n' b)) (hs : C.TamePairedTori E s s') :
    C.PairedWords E (m * (C.point s * (l.map n).prod))
      (m' * (E.point s' * (l.map n').prod)) := by
  classical
  obtain ⟨s₁, s₁', e₁, e₁', h₁⟩ := hm.reflect hs
  by_cases ha : a ∈ l
  · obtain ⟨r, r', er, er', hr⟩ := hm.scale (hn a ha)
    refine ⟨s₁ * r, s₁' * r', a :: l, n, n', ?_, ?_, ?_, h₁.mul hr⟩
    · rw [← mul_assoc, e₁, er, point_mul, List.map_cons, List.prod_cons]
      group
    · rw [← mul_assoc, e₁', er', point_mul, List.map_cons, List.prod_cons]
      group
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hn b ha
      · exact hn b hb
  · have hl : ∀ b ∈ l, b ≠ a := fun b hb hba => ha (hba ▸ hb)
    have hmap : l.map (Function.update n a m) = l.map n :=
      List.map_congr_left fun b hb => Function.update_of_ne (hl b hb) _ _
    have hmap' : l.map (Function.update n' a m') = l.map n' :=
      List.map_congr_left fun b hb => Function.update_of_ne (hl b hb) _ _
    refine ⟨s₁, s₁', a :: l, Function.update n a m, Function.update n' a m', ?_, ?_, ?_, h₁⟩
    · rw [List.map_cons, List.prod_cons, hmap, Function.update_self, ← mul_assoc, e₁,
        mul_assoc]
    · rw [List.map_cons, List.prod_cons, hmap', Function.update_self, ← mul_assoc, e₁',
        mul_assoc]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [Function.update_self, Function.update_self]
        exact hm
      · rw [Function.update_of_ne (hl b hb), Function.update_of_ne (hl b hb)]
        exact hn b hb

/-- A word of paired lifts followed by a paired word is a paired word. -/
theorem PairedWords.list_mul {l : List S} {m : S → GeometricLie.Points K C.G}
    {m' : S → GeometricLie.Points K' E.G} (hm : ∀ a ∈ l, C.TamePairedLifts E a (m a) (m' a))
    {v : GeometricLie.Points K C.G} {v' : GeometricLie.Points K' E.G}
    (hv : C.PairedWords E v v') :
    C.PairedWords E ((l.map m).prod * v) ((l.map m').prod * v') := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil, one_mul] using hv
  | cons a l ih =>
    obtain ⟨s, s', l₁, n, n', e, e', hn, hs⟩ :=
      ih fun b hb => hm b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, mul_assoc, e,
      e']
    exact (hm a List.mem_cons_self).cons hn hs

/-- Paired words multiply. -/
theorem PairedWords.mul {u v : GeometricLie.Points K C.G} {u' v' : GeometricLie.Points K' E.G}
    (hu : C.PairedWords E u u') (hv : C.PairedWords E v v') :
    C.PairedWords E (u * v) (u' * v') := by
  obtain ⟨t, t', l, m, m', rfl, rfl, hm, ht⟩ := hu
  obtain ⟨s, s', l₁, n, n', e, e', hn, hs⟩ := PairedWords.list_mul hm hv
  refine ⟨t * s, t' * s', l₁, n, n', ?_, ?_, hn, ht.mul hs⟩
  · rw [mul_assoc, e, point_mul, mul_assoc]
  · rw [mul_assoc, e', point_mul, mul_assoc]

/-- A rank-one lift of a changed chart is the conjugate of a rank-one lift of the
original chart with the same scalar. -/
theorem IsRootLift.of_rechart {a : S} {c : Kˣ} {g n : GeometricLie.Points K C.G}
    (h : (C.rechart g).IsRootLift a c n) : C.IsRootLift a c (g⁻¹ * n * g) := by
  obtain ⟨x, y, hx, hy, hrel, htan, hn⟩ := h
  refine ⟨x, y, hx, hy, hrel, htan, ?_⟩
  rw [hn]
  change g⁻¹ * ((g * C.g) * _ * (g * C.g)⁻¹) * g = _
  group
  rfl

/-- Paired words of the changed charts, conjugated back, are paired words of the original
charts. -/
theorem PairedWords.of_rechart {g : GeometricLie.Points K C.G}
    {g' : GeometricLie.Points K' E.G} {u : GeometricLie.Points K C.G}
    {u' : GeometricLie.Points K' E.G} (h : (C.rechart g).PairedWords (E.rechart g') u u') :
    C.PairedWords E (g⁻¹ * u * g) (g'⁻¹ * u' * g') := by
  obtain ⟨t, t', l, n, n', rfl, rfl, hn, ht⟩ := h
  refine ⟨t, t', l, fun a => g⁻¹ * (show GeometricLie.Points K C.G from n a) * g,
    fun a => g'⁻¹ * (show GeometricLie.Points K' E.G from n' a) * g', ?_, ?_, ?_, ht⟩
  · rw [rechart_point, ← conj_list_prod]
    group
  · rw [rechart_point, ← conj_list_prod]
    group
  · intro a ha
    obtain ⟨c, c', x, y, hc, hc', hcx, hcy, hxy⟩ := hn a ha
    exact ⟨c, c', x, y, hc.of_rechart, hc'.of_rechart, hcx, hcy, hxy⟩

end Chart

/-- A paired change of torus in the changed charts composes with the paired change
that produced them. -/
theorem pairedTransportersMul : PairedTransportersMulStatement.{i,x,y,r,u,u'} := by
  intro D S k _ _ F _ _ _ _ L _ _ _ _ A B P A' B' Q C E N _ _ g h g' h' H₁ H₂
  obtain ⟨hg, hg', H₁⟩ := H₁
  obtain ⟨hh, hh', H₂⟩ := H₂
  refine ⟨fun σ hσ => by rw [smul_mul', hh σ hσ, hg σ hσ],
    fun σ hσ => by rw [smul_mul', hh' σ hσ, hg' σ hσ], fun τ σ σ' hτ hτ' => ?_⟩
  have e : (h * g)⁻¹ * σ • (h * g) = (g⁻¹ * (h⁻¹ * σ • h) * g) * (g⁻¹ * σ • g) := by
    rw [smul_mul']
    group
  have e' : (h' * g')⁻¹ * σ' • (h' * g') =
      (g'⁻¹ * (h'⁻¹ * σ' • h') * g') * (g'⁻¹ * σ' • g') := by
    rw [smul_mul']
    group
  rw [e, e']
  exact Chart.PairedWords.mul (Chart.PairedWords.of_rechart (H₂ τ σ σ' hτ hτ'))
    (H₁ τ σ σ' hτ hτ')

end Langlands.Endoscopy.Weighted.Facet
