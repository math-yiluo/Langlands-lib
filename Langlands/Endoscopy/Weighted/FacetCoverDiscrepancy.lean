import Langlands.Endoscopy.Weighted.FacetCoverPrincipal

/-! # Galois discrepancy on the graph of the comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {I : Type i} [Finite I]
  {β : Module.Basis I ℤ (Chart.corootModule R)} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {J : GroupScheme (Spec (CommRingCat.of F))} {p : J ⟶ C.G}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'} {E : Chart R Q}
  {J' : GroupScheme (Spec (CommRingCat.of L))} {p' : J' ⟶ E.G}
  (S : C.CoverGenerators p β) (T : E.CoverGenerators p' β)

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L
local notation "Ψ" => C.p.toSplitPinning.rootDatum
local notation "ι" => C.p.toSplitPinning.rootIndex
local notation "Γ" => Gal(K/F)
local notation "Γ'" => Gal(K'/L)

variable {S T} (h : Signs S T) (m : Link S T)

omit [Finite I] in
theorem link_lift (a : R) : ∃ x : m.M, x.val = S.lift a ∧ m.φ x = T.lift a := by
  obtain ⟨j, rfl⟩ := C.L.index.surjective a
  obtain ⟨x, hx, hx', -⟩ := m.lift j
  exact ⟨x, hx, hx'⟩

omit [Finite I] in
theorem link_column (a : R) (u : B.tameFieldˣ) :
    ∃ x : m.M, x.val = S.cor a (tame B u) ∧ m.φ x = T.cor a (tame B' (P.leadingTransfer Q u)) := by
  obtain ⟨x, hx, hx', -⟩ := m.tor (column β a u)
  exact ⟨x, hx.trans (eval_column S _ _ _),
    hx'.trans (eval_column T ((tame B').comp (P.leadingTransfer Q)) _ _)⟩

variable {t : Transport R k} (hC : C.Realizes t) (hE : E.Realizes t)

include hC hE in
theorem transport_torus {τ : TameOperator k} {σ : Γ} {δ : Γ'}
    (hs : τ.RealizedBy B σ) (hd : τ.RealizedBy B' δ) (x : I → B.tameFieldˣ) :
    ∃ y : m.M, y.val = σ • tor S x ∧ m.φ y = δ • transfer P T x := by
  refine column_induction β (p := fun x => ∃ y : m.M,
    y.val = σ • tor S x ∧ m.φ y = δ • transfer P T x) ?_ ?_ ?_ x
  · exact ⟨1, by rw [map_one, smul_one]; rfl, by rw [map_one, map_one, smul_one]⟩
  · rintro a b ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
    exact ⟨y * z, by rw [Subgroup.coe_mul, hy, hz, map_mul, smul_mul'],
      by rw [map_mul, hy', hz', map_mul, smul_mul']⟩
  · intro a u
    obtain ⟨_, -, -, h₁⟩ := multiplier S hC hs a
    obtain ⟨_, -, -, h₂⟩ := multiplier T hE hd a
    obtain ⟨s, hs', es⟩ := hs
    obtain ⟨d, hd', ed⟩ := hd
    let v := Units.map s.toMonoidHom u
    have he : Units.map d.toMonoidHom (P.leadingTransfer Q u) = P.leadingTransfer Q v :=
      Units.ext (P.leadingTransfer_galois Q hs' hd' (x := u) (y := v) rfl)
    obtain ⟨y, hy, hy'⟩ := link_column m (t.index τ a) v
    refine ⟨y, ?_, ?_⟩
    · unfold tor
      rw [eval_column, h₁, galois_tame es]; exact hy
    · unfold transfer
      rw [eval_column, h₂, MonoidHom.comp_apply, galois_tame ed, he]; exact hy'

include hC hE in
omit [Finite I] in
theorem transport_lift {τ : TameOperator k} {σ : Γ} {δ : Γ'}
    (hs : τ.RealizedBy B σ) (hd : τ.RealizedBy B' δ) (a : R) :
    ∃ y : m.M, y.val = σ • S.lift a ∧ m.φ y * (δ • T.lift a)⁻¹ ∈ (principal T).range := by
  obtain ⟨u, ⟨hu, eu⟩, h₁, -⟩ := multiplier S hC hs a
  obtain ⟨v, ⟨hv, ev⟩, h₂, -⟩ := multiplier T hE hd a
  have hmatch := SameGradedTerm.of_nonzero (hx := hu) (hy := hv) (t.residue τ a).ne_zero eu ev
  have hdv : P.leadingTransfer Q u / v ∈ B'.principalUnits := by
    rw [← ker_transfer Q, ← inv_div, map_inv,
      P.leadingTransfer_discrepancy Q (x := u) (y := v) hmatch, inv_one]
  let c := t.index τ a
  obtain ⟨y, hy, hy'⟩ := link_column m c u
  obtain ⟨z, hz, hz'⟩ := link_lift m c
  refine ⟨y * z, by rw [Subgroup.coe_mul, hy, hz, h₁], ?_⟩
  rw [map_mul, hy', hz', h₂, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  refine ⟨column β c (⟨_, hdv⟩ : B'.principalUnits), ?_⟩
  unfold principal
  rw [eval_column]
  change T.cor c (tame B' (P.leadingTransfer Q u / v)) = _
  rw [map_div, map_div, div_eq_mul_inv]

include h hC hE in
/-- The comparison graph is Galois stable modulo target principal units. -/
theorem discrepancy {τ : TameOperator k} {σ : Γ} {δ : Γ'}
    (hs : τ.RealizedBy B σ) (hd : τ.RealizedBy B' δ) (x : m.M) :
    ∃ y : m.M, y.val = σ • x.val ∧ m.φ y * (δ • m.φ x)⁻¹ ∈ (principal T).range := by
  refine m.induction (p := fun z z' _ => ∃ y : m.M,
    y.val = σ • z ∧ m.φ y * (δ • z')⁻¹ ∈ (principal T).range) ?_ ?_ ?_ ?_ x
  · intro a
    obtain ⟨y, hy, hy'⟩ := transport_torus m hC hE hs hd a
    exact ⟨y, hy, by rw [hy', mul_inv_cancel]; exact (principal T).range.one_mem⟩
  · exact fun i => transport_lift m hC hE hs hd (C.L.index i)
  · rintro a a' _ b b' _ ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
    refine ⟨y * z, by rw [Subgroup.coe_mul, hy, hz, smul_mul'], ?_⟩
    rw [map_mul, smul_mul']
    have h₁ := (Subgroup.mem_normalizer_iff.mp (principal_normal h m y) _).mp hz'
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using
      (principal T).range.mul_mem h₁ hy'
  · rintro a a' _ ⟨y, hy, hy'⟩
    refine ⟨y⁻¹, by rw [Subgroup.coe_inv, hy, smul_inv'], ?_⟩
    rw [map_inv, smul_inv', inv_inv]
    have h₁ := (Subgroup.mem_normalizer_iff''.mp (principal_normal h m y) _).mp
      ((principal T).range.inv_mem hy')
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using h₁

include hC hE in
theorem link_wild (x : m.M) :
    (∀ ρ ∈ B.tameField.fixingSubgroup, ρ • x.val = x.val) ∧
    (∀ ρ ∈ B'.tameField.fixingSubgroup, ρ • m.φ x = m.φ x) := by
  have fixed {ρ : Γ} (hρ : ρ ∈ B.tameField.fixingSubgroup) (a : I → B.tameFieldˣ) :
      ρ • tor S a = tor S a := by
    change ρ • S.tor _ = S.tor _
    rw [wild_tor S hC hρ]
    exact congrArg S.tor (funext fun j => Units.ext <|
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ _ (a j).val.property)
  have fixed' {ρ : Γ'} (hρ : ρ ∈ B'.tameField.fixingSubgroup) (a : I → B.tameFieldˣ) :
      ρ • transfer P T a = transfer P T a := by
    change ρ • T.tor _ = T.tor _
    rw [wild_tor T hE hρ]
    exact congrArg T.tor (funext fun j => Units.ext <|
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ _ (P.leadingTransfer Q (a j)).val.property)
  refine m.induction (p := fun z z' _ =>
    (∀ ρ ∈ B.tameField.fixingSubgroup, ρ • z = z) ∧
    (∀ ρ ∈ B'.tameField.fixingSubgroup, ρ • z' = z')) ?_ ?_ ?_ ?_ x
  · exact fun a => ⟨fun _ hr => fixed hr a, fun _ hr => fixed' hr a⟩
  · exact fun i => ⟨fun _ hr => (wild S hC hr _).1, fun _ hr => (wild T hE hr _).1⟩
  · rintro a a' _ b b' _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun ρ hr => by rw [smul_mul', ha ρ hr, hb ρ hr],
      fun ρ hr => by rw [smul_mul', ha' ρ hr, hb' ρ hr]⟩
  · rintro a a' _ ⟨ha, ha'⟩
    exact ⟨fun ρ hr => by rw [smul_inv', ha ρ hr], fun ρ hr => by rw [smul_inv', ha' ρ hr]⟩

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
