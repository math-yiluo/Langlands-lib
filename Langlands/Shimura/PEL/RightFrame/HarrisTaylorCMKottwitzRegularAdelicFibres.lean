import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # The real and local factors of regular adelic class fibres -/

noncomputable section

open NumberField
open Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzDual
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

private theorem conjugate_map {G H : Type*} [Group G] [Group H] (f : G →* H) {x y : G}
    (h : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f g, by simpa only [_root_.map_mul, map_inv] using congrArg f hg⟩

private theorem isTwistedConjugate_id_iff {G : Type*} [Group G] {x y : G} :
    IsTwistedConjugate ⊤ (MonoidHom.id G) x y ↔ IsConj x y := by
  constructor
  · rintro ⟨g, _, hg⟩
    change g⁻¹ * x * g = y at hg
    exact isConj_iff.mpr ⟨g⁻¹, by simpa only [inv_inv] using hg⟩
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    exact ⟨g⁻¹, Subgroup.mem_top _, by simpa only [twistedConj, MonoidHom.id_apply, inv_inv] using hg⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ}
  (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "Gℝ" => (σ).Points ℝ
local notation "Gp" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "Gaway" => (σ).PrimeToPoints p

omit [Module.Finite ℚ A] in
private theorem stableAtP_iff (γ : (σ).similitudes) (y : Gp) :
    KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) γ) y ↔
    IsConj ((σ).diagonalPoints (AlgebraicClosure (BaseField p)) γ)
      ((σ).pointsMap (IsScalarTower.toAlgHom ℚ (BaseField p) _) y) := by
  let e := (IsAlgClosure.equivOfEquiv (AlgebraicClosure (BaseField p)) (PadicAlgCl p)
    (baseFieldEquiv p).toRingEquiv).toRatAlgEquiv
  have he : e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ (BaseField p) _) = baseEmbedding p := by
    ext x
    exact IsAlgClosure.equivOfEquiv_algebraMap _ _ (baseFieldEquiv p).toRingEquiv x
  let m := (σ).pointsEquiv e
  have hγ : m ((σ).diagonalPoints (AlgebraicClosure (BaseField p)) γ) =
      baseGeometricPoints ((σ).diagonalPoints (BaseField p) γ : Gp) := by
    rw [show baseGeometricPoints = (σ).pointsMap (baseEmbedding p) from rfl,
      pointsMap_diagonalPoints]
    exact (σ).pointsMap_diagonalPoints _ _
  have hy : m ((σ).pointsMap (IsScalarTower.toAlgHom ℚ (BaseField p) _) y) =
      baseGeometricPoints y := by
    rw [show m _ = (σ).pointsMap e.toAlgHom _ from rfl, pointsMap_apply_apply, he]
    rfl
  have hstable : KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) γ) y ↔
      IsConj (baseGeometricPoints ((σ).diagonalPoints (BaseField p) γ : Gp))
        (baseGeometricPoints y) := by
    rw [isConj_comm, isConj_iff]
    exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by simpa only [inv_inv] using hg⟩,
      fun ⟨g, hg⟩ => ⟨g⁻¹, by simpa only [inv_inv] using hg⟩⟩
  rw [hstable, ← hγ, ← hy]
  constructor
  · intro h
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      conjugate_map m.symm.toMonoidHom h
  · exact conjugate_map m.toMonoidHom

/-- Stable local components are the real and \(p\)-adic stable components and
geometric conjugacy at every prime-to-\(p\) place. -/
theorem hasStableLocalComponents_split (γ : (σ).similitudes) (x : Gℝ) (y : (σ).FiniteAdelicPoints) :
    HasStableLocalComponents D γ x y ↔
      KottwitzReal.IsStablyConjugate D ((σ).diagonalPoints ℝ γ) x ∧
      KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) γ) ((localSplit p σ y).1 : Gp) ∧
      (⟨γ, (localSplit p σ y).2, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents := by
  rw [HasStableLocalComponents, and_congr_right_iff]
  intro _
  rw [stableAtP_iff, localSplit_apply_fst]
  have haway (v : PrimeToFinitePlace p) :
      DefiniteForms.primeToLocalMap σ p v (localSplit p σ y).2 = (σ).finiteLocalMap v.1 y := by
    rw [localSplit_apply, DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit]
  constructor
  · intro h
    refine ⟨h (rationalPrimePlace p), fun v => ?_⟩
    simpa only [haway v] using h v.1
  · rintro ⟨hp, hAway⟩ v
    by_cases hv : v = rationalPrimePlace p
    · subst v
      exact hp
    · let v' : PrimeToFinitePlace p := ⟨v, fun h => hv (eq_rationalPrimePlace p h)⟩
      simpa only [haway v'] using hAway v'

/-- The ordinary conjugacy class of the away entry of a regular adelic class. -/
def regularAdelicAwayClass (a : RegularRationalStableClass D) (b : RegularAdelicClass D a) :
    ConjClasses Gaway := by
  refine Quotient.liftOn b (fun z => ConjClasses.mk (localSplit p σ z.val.2).2) ?_
  intro z z' h
  change IsConj z.val.1 z'.val.1 ∧ IsConj z.val.2 z'.val.2 at h
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr
    (conjugate_map ((MonoidHom.snd Gp Gaway).comp (localSplit p σ).toMonoidHom) h.2)

/-- The projected class records ordinary conjugacy of the away entry. -/
theorem regularAdelicAwayClass_eq_iff (a : RegularRationalStableClass D)
    (b : RegularAdelicClass D a) (x : Gaway) :
    regularAdelicAwayClass D p a b = ConjClasses.mk x ↔
      IsConj (localSplit p σ (Quotient.out b).val.2).2 x := by
  have h : regularAdelicAwayClass D p a b =
      ConjClasses.mk (localSplit p σ (Quotient.out b).val.2).2 :=
    congrArg (regularAdelicAwayClass D p a) (Quotient.out_eq b).symm
  rw [h, ConjClasses.mk_eq_mk_iff_isConj]

/-- A fibre over an ordinary away class is indexed by the real and local
ordinary conjugacy representatives in the given rational stable class. -/
abbrev RegularAdelicFibreEquivalenceStatement : Prop :=
  ∀ (a : RegularRationalStableClass D) (x : Gaway),
    (⟨a.representative.val, x, 1⟩ : KottwitzTriple D p ℚ).HasMatchingAwayComponents →
    ∀ (rReal : ConjugacyRepresentatives (MonoidHom.id Gℝ)
        {y | KottwitzReal.IsStablyConjugate D ((σ).diagonalPoints ℝ a.representative.val) y})
      (rp : ConjugacyRepresentatives (MonoidHom.id Gp)
        {y | KottwitzLocal.IsStablyConjugate ((σ).diagonalPoints (BaseField p) a.representative.val) y}),
      ∃ e : {b : RegularAdelicClass D a // regularAdelicAwayClass D p a b = ConjClasses.mk x} ≃
          Fin rReal.count × Fin rp.count,
        ∀ b,
          IsConj (rReal.rep (e b).1 : Gℝ) (Quotient.out b.val).val.1 ∧
          IsConj (rp.rep (e b).2 : Gp) (localSplit p σ (Quotient.out b.val).val.2).1

theorem regularAdelicFibreEquivalence : RegularAdelicFibreEquivalenceStatement D p := by
  intro a x hAway rReal rp
  let γ := a.representative.val
  let split := localSplit p σ
  let Fibre := {b : RegularAdelicClass D a // regularAdelicAwayClass D p a b = ConjClasses.mk x}
  let Pair := Fin rReal.count × Fin rp.count
  let z (i : Pair) : {z : Gℝ × (σ).FiniteAdelicPoints // HasStableLocalComponents D γ z.1 z.2} :=
    ⟨(rReal.rep i.1, split.symm (rp.rep i.2, x)), by
      apply (hasStableLocalComponents_split D p _ _ _).mpr
      rw [show localSplit p σ (split.symm (rp.rep i.2, x)) = ((rp.rep i.2 : Gp), x)
        from split.apply_symm_apply _]
      exact ⟨(rReal.rep i.1).property, (rp.rep i.2).property, hAway⟩⟩
  let f (i : Pair) : Fibre := ⟨Quotient.mk _ (z i), by
    change ConjClasses.mk (split (split.symm (rp.rep i.2, x))).2 = _
    rw [split.apply_symm_apply]⟩
  have hf₁ (i : Pair) : (split (z i).val.2).1 = (rp.rep i.2 : Gp) :=
    congrArg Prod.fst (split.apply_symm_apply (rp.rep i.2, x))
  have hinj : Function.Injective f := by
    intro i j h
    have hc : IsConj (z i).val.1 (z j).val.1 ∧ IsConj (z i).val.2 (z j).val.2 :=
      Quotient.exact (congrArg Subtype.val h)
    have hp := conjugate_map ((MonoidHom.fst Gp Gaway).comp split.toMonoidHom) hc.2
    change IsConj (split (z i).val.2).1 (split (z j).val.2).1 at hp
    rw [hf₁, hf₁] at hp
    exact Prod.ext (rReal.distinct _ _ (isTwistedConjugate_id_iff.mpr hc.1))
      (rp.distinct _ _ (isTwistedConjugate_id_iff.mpr hp))
  have hsurj : Function.Surjective f := by
    intro b
    let y := Quotient.out b.val
    have hy : Quotient.mk _ y = b.val := Quotient.out_eq _
    have hstable := (hasStableLocalComponents_split D p γ y.val.1 y.val.2).mp y.property
    obtain ⟨i, hi⟩ := rReal.covers ⟨y.val.1, hstable.1⟩
    obtain ⟨j, hj⟩ := rp.covers ⟨(split y.val.2).1, hstable.2.1⟩
    have hx : IsConj x (split y.val.2).2 :=
      ((regularAdelicAwayClass_eq_iff D p a b.val x).mp b.property).symm
    obtain ⟨g, hg⟩ := isConj_iff.mp (isTwistedConjugate_id_iff.mp hj)
    obtain ⟨k, hk⟩ := isConj_iff.mp hx
    have hprod : IsConj ((rp.rep j : Gp), x) (split y.val.2) :=
      isConj_iff.mpr ⟨(g, k), Prod.ext hg hk⟩
    have hfin := conjugate_map split.symm.toMonoidHom hprod
    change IsConj (z (i, j)).val.2 (split.symm (split y.val.2)) at hfin
    rw [split.symm_apply_apply] at hfin
    have hq : (Quotient.mk _ (z (i, j)) : RegularAdelicClass D a) = Quotient.mk _ y := by
      apply Quotient.sound
      exact ⟨isTwistedConjugate_id_iff.mp hi, hfin⟩
    exact ⟨(i, j), Subtype.ext (hq.trans hy)⟩
  let e := (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm
  refine ⟨e, fun b => ?_⟩
  have he : Quotient.mk _ (z (e b)) = b.val := congrArg Subtype.val (e.symm_apply_apply b)
  have hc : IsConj (z (e b)).val.1 (Quotient.out b.val).val.1 ∧
      IsConj (z (e b)).val.2 (Quotient.out b.val).val.2 :=
    Quotient.exact (he.trans (Quotient.out_eq _).symm)
  refine ⟨hc.1, ?_⟩
  have hp := conjugate_map ((MonoidHom.fst Gp Gaway).comp split.toMonoidHom) hc.2
  change IsConj (split (z (e b)).val.2).1 (split (Quotient.out b.val).val.2).1 at hp
  rwa [hf₁] at hp

end Langlands.Shimura.KottwitzGlobal
