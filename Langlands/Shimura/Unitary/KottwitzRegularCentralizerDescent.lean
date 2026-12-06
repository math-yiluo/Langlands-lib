import Langlands.Shimura.Unitary.KottwitzRegularCentralizerModel
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Transport of ordinary and twisted centralizer models at split charts -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open GroupScheme Langlands.BaseChange Langlands.TraceFormula

/-- Conjugation induces an isomorphism of ordinary centralizers. -/
def ordinaryCentralizerConj {G : Type*} [Group G] {x y g : G} (hy : g * x * g⁻¹ = y) :
    twistedCentralizer (MonoidHom.id G) x ≃* twistedCentralizer (MonoidHom.id G) y := by
  let e := MulAut.conj g
  let C := twistedCentralizer (MonoidHom.id G) x
  refine (e.subgroupMap C).trans (MulEquiv.subgroupCongr ?_)
  ext s
  rw [Subgroup.mem_map, mem_twistedCentralizer_id_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [← hy]
    exact ((mem_twistedCentralizer_id_iff x t).mp ht).map e
  · intro hs
    refine ⟨e.symm s, (mem_twistedCentralizer_id_iff x _).mpr ?_, e.apply_symm_apply s⟩
    change e x = y at hy
    rw [← hy] at hs
    simpa only [MulEquiv.symm_apply_apply] using (hs.map e.symm)

@[simp]
theorem ordinaryCentralizerConj_val {G : Type*} [Group G] {x y g : G}
    (hy : g * x * g⁻¹ = y) (s : twistedCentralizer (MonoidHom.id G) x) :
    (ordinaryCentralizerConj hy s).val = g * s.val * g⁻¹ := rfl

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

set_option hygiene false in
local notation "F" => BaseField p

private theorem centralizerOn_eq_twistedCentralizer_id (R : CommAlgCat (CommRingCat.of F))
    (x : LocalPoints σ (rationalPrimePlace p)) :
    centralizerOn (p := p) (AlgHom.id F F) x R =
      twistedCentralizer (MonoidHom.id _) (basePointsMap (F ⊗[F] R) x) := by
  ext s
  rw [mem_centralizerOn_id_iff, mem_twistedCentralizer_id_iff]

private def centralizerOnConj (R : CommAlgCat (CommRingCat.of F))
    {x y g : LocalPoints σ (rationalPrimePlace p)} (hy : g * x * g⁻¹ = y) :
    centralizerOn (p := p) (AlgHom.id F F) x R ≃* centralizerOn (p := p) (AlgHom.id F F) y R := by
  let f := basePointsMap (F ⊗[F] R) (σ := σ) (p := p)
  have h : f g * f x * (f g)⁻¹ = f y := by rw [← map_inv, ← map_mul, ← map_mul, hy]
  exact (MulEquiv.subgroupCongr (centralizerOn_eq_twistedCentralizer_id R x)).trans
    ((ordinaryCentralizerConj h).trans
      (MulEquiv.subgroupCongr (centralizerOn_eq_twistedCentralizer_id R y).symm))

private theorem centralizerOnConj_val (R : CommAlgCat (CommRingCat.of F))
    {x y g : LocalPoints σ (rationalPrimePlace p)} (hy : g * x * g⁻¹ = y)
    (s : centralizerOn (p := p) (AlgHom.id F F) x R) :
    (centralizerOnConj R hy s).val =
      basePointsMap (F ⊗[F] R) g * s.val * (basePointsMap (F ⊗[F] R) g)⁻¹ := rfl

/-- Transport the affine point functor of an ordinary centralizer along rational conjugation. -/
def CentralizerModel.conj {x y g : LocalPoints σ (rationalPrimePlace p)}
    (I : CentralizerModel (p := p) (AlgHom.id F F) x) (hy : g * x * g⁻¹ = y) :
    CentralizerModel (p := p) (AlgHom.id F F) y where
  group := I.group
  affine := I.affine
  reductive := I.reductive
  points R := (I.points R).trans (centralizerOnConj R hy)
  naturality {R R'} f z := by
    simp only [MulEquiv.trans_apply, centralizerOnConj_val, I.naturality, map_mul, map_inv,
      pointsMap_basePointsMap]

section Twisted

variable (D : TestDatum.{u, v, w, uU} c θ nfun j)
attribute [local instance] extensionAlgebraInst extensionScalarTowerInst
private local instance (L : PadicField.{uU} p) : CharZero L.Carrier :=
  Algebra.charZero_of_charZero (Padic p) L.Carrier

/-- The affine twisted centralizer is represented by the same model when the twisted point
has been carried to an exact norm by a conjugator. -/
def CentralizerModel.ofExactNorm (hsplit : IsSplitAbovePrime E K p)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ q, (chartEquiv c.charts (x.1.1 : F ⊗[ℚ] A) q).charpoly.Separable)
    (I : CentralizerModel (p := p) (AlgHom.id F F) x)
    {δ h : D.ExtensionPoints} (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x)) :
    CentralizerModel (p := p) D.extensionFrobenius δ where
  group := I.group
  affine := I.affine
  reductive := I.reductive
  points R := (I.points R).trans (splitCentralizerEquiv D R hsplit hx hN hC)
  naturality {R R'} f z := by
    simp only [MulEquiv.trans_apply, splitCentralizerEquiv_apply, I.naturality]
    exact (splitCentralizerHom_natural f h (I.points R z).val).symm

end Twisted

end Langlands.Shimura.KottwitzLocal
