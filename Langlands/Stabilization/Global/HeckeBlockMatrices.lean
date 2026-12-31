import Langlands.Stabilization.Global.HeckeBlockSources

/-! # Reading proper products and Levi terms on matching Frobenius lifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
open scoped Classical NumberField Matrix
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.BaseChange.AuxiliaryTransfer

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeBlockTransfer
universe u

namespace HeckeBlockMatrices
open HeckeDualBlocks

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A stable first block and the induced action on its quotient. -/
def Upper {n k l : ℕ} (X : Mat n) (B : Mat k) (C : Mat l) : Prop :=
  ∃ (e : Fin n ≃ Fin k ⊕ Fin l) (g : ComplexGL n) (U : Matrix (Fin k) (Fin l) ℂ),
    Matrix.reindex e e (g.val * X * g.val⁻¹) = Matrix.fromBlocks B U 0 C

theorem Upper.poly {n k l : ℕ} {X : Mat n} {B : Mat k} {C : Mat l} (h : Upper X B C) :
    X.charpoly = B.charpoly * C.charpoly := by
  obtain ⟨e, g, U, he⟩ := h
  rw [← Matrix.charpoly_units_conj g X, ← Matrix.charpoly_reindex e, he,
    Matrix.charpoly_fromBlocks_zero₂₁]

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F}
  {R : HeckeRanks F K A} {L M : HeckeLower R N} {P : HeckeParameter Z K A N}
  {V : Finset (FinitePlace F)} {p : Polys F K}

/-- One fixed representative of a class. Its level is independent of the place. -/
structure Family (Z : HeckeStage F) (c : Z.U.CA Z.D) where
  level : Finset (FinitePlace F)
  a : Z.U.CAAt Z.D level
  eq : classOf a = c

variable {c : Z.U.CA Z.D}

theorem Family.exists_rep (c : Z.U.CA Z.D) : Nonempty (Family Z c) := by
  obtain ⟨V, a, ha, he⟩ := c.property
  exact ⟨V, ⟨a, ha⟩, Subtype.ext he⟩

def At (P : HeckeParameter Z K A N) (b : Family Z c) {v : FinitePlace F}
    (w : FinitePlacesAbove K v) (B : Mat N) : Prop :=
  ∃ (hv : v ∉ b.level) (x : FrobeniusLift (Z.U.L v).toMatrixLGroup),
    Quotient.mk _ x = b.a.val.value v hv ∧
    standard P (fun h => hv (b.a.val.good h)) w x = B

theorem at_poly (h : Represents P c p) (b : Family Z c) :
    ∀ᶠ v in cofinite, ∀ w : FinitePlacesAbove K v, ∀ B, At P b w B → B.charpoly = p v w := by
  obtain ⟨S, a, ha, hp⟩ := h
  have he : a.val.toClass = b.a.val.toClass := congrArg Subtype.val (ha.trans b.eq.symm)
  have eq : ∀ᶠ v in cofinite, ∀ ha : v ∉ S, ∀ hb : v ∉ b.level,
      a.val.value v ha = b.a.val.value v hb := Quotient.exact he
  have hs : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [hp, eq, hs] with v h e ha w B hb
  obtain ⟨hv, x, hx, rfl⟩ := hb
  exact h ha w x (hx.trans (e ha hv).symm)

variable (T : HeckeTransfer Y.U Y.D Z.U Z.D) (a : Y.U.CAAt Y.D V)

/-- The target lift comes from a common element of the endoscopic
subgroup with the prescribed source orbit. -/
def Image {v : FinitePlace F} (hv : v ∉ T.bad) (ha : v ∉ V)
    (x : FrobeniusLift (Z.U.L v).toMatrixLGroup) : Prop :=
  (T.embedding v hv).Matches (a.val.value v ha) (Quotient.mk _ x)

/-- A single lift at each place suffices, even though `Represents`
compares the polynomials for every lift of the target orbit. -/
theorem represents (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv))
    (hm : ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ ha : v ∉ V,
      ∃ x, Image T a hv ha x ∧ ∀ w : FinitePlacesAbove K v,
        (standard P (fun h => hv (T.target h)) w x).charpoly = p v w) :
    Represents P (T.transfer.val (classOf a)) p := by
  let c := T.transfer.val (classOf a)
  obtain ⟨b⟩ := Family.exists_rep (Z := Z) c
  refine ⟨b.level, b.a, b.eq, ?_⟩
  obtain ⟨U, W, d, e, hd, he, hmatch⟩ := (T.transfer.property (classOf a) c).mp rfl
  have hd' : ∀ᶠ v in cofinite, ∀ hu : v ∉ U, ∀ ha : v ∉ V,
      d.value v hu = a.val.value v ha := Quotient.exact hd
  have he' : ∀ᶠ v in cofinite, ∀ hw : v ∉ W, ∀ hb : v ∉ b.level,
      e.value v hw = b.a.val.value v hb :=
    Quotient.exact (he.trans (congrArg Subtype.val b.eq.symm))
  have outside (S : Finset (FinitePlace F)) : ∀ᶠ v in cofinite, v ∉ S :=
    S.finite_toSet.compl_mem_cofinite
  unfold HeckeTransfer.Matches at hmatch
  filter_upwards [hc, hm, hd', he', hmatch, outside T.bad, outside U, outside W, outside V]
    with v ch mh ed ee h hv hu hw ha hb w y hy
  obtain ⟨x, hx, hp⟩ := mh hv ha
  obtain ⟨C⟩ := ch (fun h => hv (T.target h))
  have eq : Quotient.mk (frobeniusConjugacy _) x = Quotient.mk _ y := by
    rw [hy, ← ee hw hb]
    apply Z.U.separates v (fun h => hv (T.target h))
    funext g
    rw [T.satake v hv _ _ hx g, T.satake v hv _ _ (h hv hu hw) g, ed hu ha]
  exact (C.invariant w x y eq).trans (hp w)

variable (P)

/-- The matching matrices split into the two lower standard blocks,
each multiplied by its own scalar. -/
def Product (D : Twist P L) (E : Twist P M) : Prop :=
  ∃ (b : Family L.G.Z L.c) (d : Family M.G.Z M.c),
    ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ ha : v ∉ V,
      ∃ x, Image T a hv ha x ∧ ∀ w : FinitePlacesAbove K v,
        ∃ B C, At L.G.P b w B ∧ At M.G.P d w C ∧
          Upper (standard P (fun h => hv (T.target h)) w x)
            ((D.z v w : ℂ) • B) ((E.z v w : ℂ) • C)

variable {P T a}

private theorem scaled {n : ℕ} (B : Mat n) (z : ℂˣ) :
    ((z : ℂ) • B).charpoly = scale z B.charpoly :=
  charpoly_smul_eq_scaleRoots z.ne_zero B

theorem Product.represents {D : Twist P L} {E : Twist P M}
    (h : Product P T a D E)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv)) :
    Represents P (T.transfer.val (classOf a)) (D.output * E.output) := by
  obtain ⟨b, d, h⟩ := h
  apply HeckeBlockMatrices.represents T a hc
  filter_upwards [h, at_poly D.label b, at_poly E.label d] with v hv hb hd ht ha
  obtain ⟨x, hx, hw⟩ := hv ht ha
  refine ⟨x, hx, fun w => ?_⟩
  obtain ⟨B, C, hB, hC, hu⟩ := hw w
  rw [hu.poly, scaled, scaled, hb w B hB, hd w C hC]
  rfl

variable {d : ℕ}

/-- The GL matrices at the places over the base. -/
abbrev GLFamily (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (d : ℕ) := ∀ v : FinitePlace F, FinitePlacesAbove K v → ComplexGL d

def polynomials (B : GLFamily F K d) : Polys F K := fun v w => (B v w).val.charpoly

def partner (E : Exchange P) (B : GLFamily F K d) (v : FinitePlace F)
    (w : FinitePlacesAbove K v) : Mat d := ((B v (E.swap v w)).val⁻¹)ᵀ

theorem partner_poly (E : Exchange P) (B : GLFamily F K d) (v : FinitePlace F)
    (w : FinitePlacesAbove K v) :
    (partner E B v w).charpoly = E.opposite (polynomials B) v w := by
  rw [partner, Matrix.charpoly_transpose, HeckeDualBlocks.inverse _ (B v (E.swap v w)).isUnit]
  rfl

variable (P T a)

/-- Both GL blocks, with no residual space. -/
def Full (E : Exchange P) (B : GLFamily F K d) : Prop :=
  ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ ha : v ∉ V,
    ∃ x, Image T a hv ha x ∧ ∀ w : FinitePlacesAbove K v,
      Upper (standard P (fun h => hv (T.target h)) w x) (B v w).val (partner E B v w)

/-- The paired GL blocks form a stable subspace. The quotient carries
the twisted standard block of the residual group. -/
def Residual (E : Exchange P) (B : GLFamily F K d) (D : Twist P L) : Prop :=
  ∃ b : Family L.G.Z L.c, ∀ᶠ v in cofinite, ∀ hv : v ∉ T.bad, ∀ ha : v ∉ V,
    ∃ x, Image T a hv ha x ∧ ∀ w : FinitePlacesAbove K v,
      ∃ (U : Mat (2 * d)) (C : Mat L.n), At L.G.P b w C ∧
        Upper U (B v w).val (partner E B v w) ∧
        Upper (standard P (fun h => hv (T.target h)) w x) U ((D.z v w : ℂ) • C)

variable {P T a} {E : Exchange P} {B : GLFamily F K d} {D : Twist P L}

theorem Full.represents (h : Full P T a E B)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv)) :
    Represents P (T.transfer.val (classOf a)) (polynomials B * E.opposite (polynomials B)) := by
  apply HeckeBlockMatrices.represents T a hc
  filter_upwards [h] with v hv ht ha
  obtain ⟨x, hx, hw⟩ := hv ht ha
  refine ⟨x, hx, fun w => ?_⟩
  rw [(hw w).poly, partner_poly]
  rfl

theorem Residual.represents (h : Residual P T a E B D)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv)) :
    Represents P (T.transfer.val (classOf a))
      (polynomials B * E.opposite (polynomials B) * D.output) := by
  obtain ⟨b, h⟩ := h
  apply HeckeBlockMatrices.represents T a hc
  filter_upwards [h, at_poly D.label b] with v hv hb ht ha
  obtain ⟨x, hx, hw⟩ := hv ht ha
  refine ⟨x, hx, fun w => ?_⟩
  obtain ⟨U, C, hC, hU, hu⟩ := hw w
  rw [hu.poly, hU.poly, partner_poly, scaled, hb w C hC]
  rfl

variable {t : ℝ} {s : FormalSum A.Class}

theorem Product.pair {D : Twist P L} {G : Twist P M} (h : Product P T a D G)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv))
    (hd : L.n + M.n = N) (hl : HeckeBlockRadius.Compatible P L)
    (hm : HeckeBlockRadius.Compatible P M) (ht : t ^ 2 = L.t ^ 2 + M.t ^ 2) :
    HeckeBlockSources.Pair P t (T.transfer.val (classOf a)) L M :=
  ⟨hd, hl, hm, ht, D, G, h.represents hc⟩

theorem Full.induction {B : GLFamily F K (degree s)} (h : Full P T a E B)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv))
    (hd : 2 * degree s = N) (ht : t ^ 2 = 2 * HeckeBlockRadius.square P s)
    (hs : Describes P s (polynomials B)) :
    HeckeBlockSources.Induction P R t (T.transfer.val (classOf a)) :=
  ⟨s, polynomials B, E, by have := P.positive; omega, hs, Or.inl ⟨hd, ht, h.represents hc⟩⟩

theorem Residual.induction {B : GLFamily F K (degree s)} (h : Residual P T a E B D)
    (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (Chart P hv))
    (hd : 2 * degree s + L.n = N) (hl : L.Selected) (hm : HeckeBlockRadius.Compatible P L)
    (ht : t ^ 2 = 2 * HeckeBlockRadius.square P s + L.t ^ 2)
    (hs : Describes P s (polynomials B)) :
    HeckeBlockSources.Induction P R t (T.transfer.val (classOf a)) :=
  ⟨s, polynomials B, E, by have := L.lt; omega, hs, Or.inr ⟨L, D, hd, hl, hm, ht, h.represents hc⟩⟩

end HeckeBlockMatrices
open HeckeBlockMatrices

/-- Recover the proper labels from one matching target lift at each
good place, with standard matrix blocks and the squared sizes. -/
def HeckeBlockMatricesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z Y : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (T : HeckeTransfer Y.U Y.D Z.U Z.D)
    {V : Finset (FinitePlace F)} (a : Y.U.CAAt Y.D V),
    (∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart P hv)) →
    let c := T.transfer.val (classOf a)
    ∀ t : ℝ,
    (∀ (L M : HeckeLower R N) (D : Twist P L) (G : Twist P M), Product P T a D G →
      Represents P c (D.output * G.output) ∧
      (L.n + M.n = N → HeckeBlockRadius.Compatible P L → HeckeBlockRadius.Compatible P M →
        t ^ 2 = L.t ^ 2 + M.t ^ 2 → HeckeBlockSources.Pair P t c L M)) ∧
    ∀ (E : Exchange P) (s : FormalSum A.Class) (B : GLFamily F K (degree s)),
      Describes P s (polynomials B) →
      (Full P T a E B → 2 * degree s = N → t ^ 2 = 2 * HeckeBlockRadius.square P s →
        HeckeBlockSources.Induction P R t c) ∧
      ∀ (L : HeckeLower R N) (D : Twist P L), Residual P T a E B D →
        2 * degree s + L.n = N → L.Selected → HeckeBlockRadius.Compatible P L →
        t ^ 2 = 2 * HeckeBlockRadius.square P s + L.t ^ 2 → HeckeBlockSources.Induction P R t c

end Langlands.Stabilization.Global
