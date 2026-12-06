import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerTorus
import Langlands.Shimura.Unitary.KottwitzSplitChartCentralizer
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Etale.Pi

/-! # The finite étale algebra of a split chart centralizer -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Polynomial
open Algebra.TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality
open GroupScheme Langlands.BaseChange Langlands.CentralSimple

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)
variable (x : LocalPoints σ (rationalPrimePlace p))

private abbrev Upper := {q : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E q}

private abbrev Completion (q : Upper (E := E) (K := K) (p := p)) := q.1.1.adicCompletion K

private abbrev Matrices :=
  ∀ q : Upper (E := E) (K := K) (p := p), Matrix (Fin n) (Fin n) (Completion q)

private abbrev chartPoint : Matrices (E := E) (K := K) (n := n) (p := p) × BaseField p :=
  (fun q => chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) q.1, x.1.2)

private abbrev Factors (q : Upper (E := E) (K := K) (p := p)) :=
  AdjoinRoot ((chartPoint c x).1 q).charpoly

private abbrev ChartAlgebra := (∀ q, Factors c x q) × BaseField p

private instance finiteFactors (q : Upper (E := E) (K := K) (p := p)) :
    Module.Finite (BaseField p) (Factors c x q) := by
  have : Module.Finite (Completion q) (Factors c x q) :=
    ((chartPoint c x).1 q).charpoly_monic.finite_adjoinRoot
  exact Module.Finite.trans (Completion q) _

private instance chartAlgebraSmall : Small.{0} (ChartAlgebra c x) :=
  small_of_injective (Module.finBasis (BaseField p) (ChartAlgebra c x)).repr.injective

/-- The characteristic-polynomial algebras of the upper factors, together with the multiplier. -/
abbrev RegularChartAlgebra := Shrink.{0} (ChartAlgebra c x)

private def unshrink : RegularChartAlgebra c x ≃ₐ[BaseField p] ChartAlgebra c x :=
  Shrink.algEquiv (BaseField p) _

instance : Module.Finite (BaseField p) (RegularChartAlgebra c x) :=
  Module.Finite.of_surjective (unshrink c x).symm.toLinearMap (unshrink c x).symm.surjective

/-- The centralizer algebra is finite étale whenever the upper chart components are regular. -/
theorem regularChartAlgebra_etale
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    Algebra.Etale (BaseField p) (RegularChartAlgebra c x) := by
  let F := BaseField p
  have : CharZero F := Algebra.charZero_of_charZero ℚ F
  let etaleFactor (q : Upper (E := E) (K := K) (p := p)) :
      Algebra.Etale F (Factors c x q) := by
    have : CharZero (Completion q) := Algebra.charZero_of_charZero F (Completion q)
    have : Algebra.IsSeparable F (Completion q) := inferInstance
    have : Algebra.FormallyEtale F (Completion q) :=
      Algebra.FormallyEtale.of_isSeparable F (Completion q)
    have : Algebra.Etale F (Completion q) :=
      ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    have := (regularMatrixCentralizerAlgebra (Completion q) n _ (hx q)).1
    exact Algebra.Etale.comp F (Completion q) (Factors c x q)
  let liftEquiv : ULift.{v} F ≃ₐ[F] F := AlgEquiv.ofRingEquiv (f := ULift.ringEquiv) fun _ => rfl
  let C : Option (Upper (E := E) (K := K) (p := p)) → Type v
    | none => ULift.{v} F
    | some q => Factors c x q
  let _ : ∀ i, CommRing (C i) := fun i => by cases i <;> exact inferInstance
  let _ : ∀ i, Algebra F (C i) := fun i => by cases i <;> exact inferInstance
  have : ∀ i, Algebra.Etale F (C i) := fun i => by
    cases i
    · exact Algebra.Etale.of_equiv liftEquiv.symm
    · exact etaleFactor _
  let e : (∀ i, C i) ≃ₐ[F] ChartAlgebra c x :=
    AlgEquiv.ofRingEquiv
      (f := RingEquiv.piOptionEquivProd.trans
        ((RingEquiv.prodCongr liftEquiv.toRingEquiv (RingEquiv.refl _)).trans
          RingEquiv.prodComm)) fun r => rfl
  exact Algebra.Etale.of_equiv (e.trans (unshrink c x).symm)

private def evaluation : ChartAlgebra c x →ₐ[BaseField p]
    Matrices (E := E) (K := K) (n := n) (p := p) × BaseField p :=
  (AlgHom.pi fun q => ((charpolyRootEvaluation ((chartPoint c x).1 q)).restrictScalars
    (BaseField p)).comp (Pi.evalAlgHom (BaseField p) (Factors c x) q)).prodMap (AlgHom.id _ _)

private theorem evaluation_injective
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    Function.Injective (evaluation c x) := by
  intro a b hab
  apply Prod.ext
  · funext q
    apply (regularMatrixCentralizerAlgebra (Completion q) n _ (hx q)).2.2.1
    exact congrFun (congrArg Prod.fst hab) q
  · have h := congrArg Prod.snd hab
    exact h

private theorem mem_range_evaluation
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable)
    (b : Matrices (E := E) (K := K) (n := n) (p := p) × BaseField p) :
    b ∈ Set.range (evaluation c x) ↔ Commute b (chartPoint c x) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine Prod.ext (funext fun q => ?_) (mul_comm _ _)
    exact ((regularMatrixCentralizerAlgebra (Completion q) n _ (hx q)).2.2.2 _).mp
      ⟨a.1 q, rfl⟩
  · intro hb
    have h (q : Upper (E := E) (K := K) (p := p)) :
        ∃ a : Factors c x q, charpolyRootEvaluation ((chartPoint c x).1 q) a = b.1 q :=
      ((regularMatrixCentralizerAlgebra (Completion q) n _ (hx q)).2.2.2 _).mpr
        (congrFun (congrArg Prod.fst hb.eq) q)
    choose a ha using h
    exact ⟨(a, b.2), Prod.ext (funext ha) rfl⟩

private def commutantEquiv (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    RegularChartAlgebra c x ≃ₐ[BaseField p] Subalgebra.centralizer (BaseField p) {chartPoint c x} :=
  (unshrink c x).trans <| AlgEquiv.ofBijective ((evaluation c x).codRestrict _ fun a => by
    simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using
      ((mem_range_evaluation c x hx _).mp ⟨a, rfl⟩).eq.symm) ⟨fun _ _ h =>
    evaluation_injective c x hx (congrArg Subtype.val h), fun b => by
    have hb := b.property
    rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton] at hb
    obtain ⟨a, ha⟩ := (mem_range_evaluation c x hx b.val).mpr (Commute.symm hb)
    exact ⟨a, Subtype.ext ha⟩⟩

section ScalarExtension

set_option hygiene false in
local notation "F" => BaseField p
set_option hygiene false in
local notation "M" => Matrices (E := E) (K := K) (n := n) (p := p)

variable (S : Type*) [CommRing S] [Algebra F S]

private def tensorChart : S ⊗[F] (M × F) ≃ₐ[F] UpperExtensionMatrices E K n p S × S := by
  classical
  exact (Algebra.TensorProduct.prodRight F F S M F).trans <|
    AlgEquiv.prodCongr
      ((Algebra.TensorProduct.piRight F F S
        (fun q : Upper (E := E) (K := K) (p := p) =>
          Matrix (Fin n) (Fin n) (Completion q))).trans <|
        AlgEquiv.piCongrRight fun q => (tensorMatrixEquiv F (Completion q) S).trans
          ((Algebra.TensorProduct.comm F S (Completion q)).mapMatrix))
      (Algebra.TensorProduct.rid F F S)

private theorem tensorChart_fst_tmul (s : S) (a : M × F)
    (q : Upper (E := E) (K := K) (p := p)) (i j : Fin n) :
    ((tensorChart (E := E) (K := K) (n := n) (p := p) S (s ⊗ₜ[F] a)).1 q) i j =
      a.1 q i j ⊗ₜ[F] s := by
  change (Algebra.TensorProduct.comm F S (Completion q))
    (tensorMatrixEquiv F (Completion q) S (s ⊗ₜ[F] a.1 q) i j) = _
  rw [tensorMatrixEquiv_tmul, Algebra.TensorProduct.comm_tmul]

private theorem tensorChart_snd_tmul (s : S) (a : M × F) :
    (tensorChart (E := E) (K := K) (n := n) (p := p) S (s ⊗ₜ[F] a)).2 = a.2 • s := rfl

private def tensorCommutant (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    S ⊗[F] RegularChartAlgebra c x ≃ₐ[F]
      Subalgebra.centralizer S {(1 : S) ⊗ₜ[F] chartPoint c x} :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[F] S) (commutantEquiv c x hx)).trans
    ((baseChangeElementCentralizer S (chartPoint c x)).restrictScalars F)

private def tensorEvaluation (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    S ⊗[F] RegularChartAlgebra c x →ₐ[F] UpperExtensionMatrices E K n p S × S :=
  (tensorChart (E := E) (K := K) (n := n) (p := p) S).toAlgHom.comp <|
    ((Subalgebra.centralizer S {(1 : S) ⊗ₜ[F] chartPoint c x}).val.restrictScalars F).comp
      (tensorCommutant c x S hx).toAlgHom

private theorem tensorEvaluation_eq (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable)
    (z : S ⊗[F] RegularChartAlgebra c x) :
    tensorEvaluation c x S hx z = tensorChart (E := E) (K := K) (n := n) (p := p) S
      (tensorCommutant c x S hx z).val := rfl

private theorem tensorEvaluation_tmul (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable)
    (s : S) (b : RegularChartAlgebra c x) :
    tensorEvaluation c x S hx (s ⊗ₜ[F] b) =
      tensorChart (E := E) (K := K) (n := n) (p := p) S
        (s ⊗ₜ[F] evaluation c x (unshrink c x b)) := rfl

private theorem tensorEvaluation_injective
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) :
    Function.Injective (tensorEvaluation c x S hx) := by
  intro z z' h
  rw [tensorEvaluation_eq, tensorEvaluation_eq] at h
  apply (tensorCommutant c x S hx).injective
  exact Subtype.val_injective ((tensorChart (E := E) (K := K) (n := n) (p := p) S).injective h)

private theorem mem_range_tensorEvaluation
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable)
    (b : UpperExtensionMatrices E K n p S × S) :
    b ∈ Set.range (tensorEvaluation c x S hx) ↔
      Commute b (tensorChart (E := E) (K := K) (n := n) (p := p) S (1 ⊗ₜ[F] chartPoint c x)) := by
  let e := tensorChart (E := E) (K := K) (n := n) (p := p) S
  let f := tensorCommutant c x S hx
  constructor
  · rintro ⟨z, rfl⟩
    rw [tensorEvaluation_eq]
    have h := (f z).property
    rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton] at h
    exact (Commute.symm h).map e
  · intro hb
    have h : Commute (1 ⊗ₜ[F] chartPoint c x) (e.symm b) := by
      change Commute b (e (1 ⊗ₜ[F] chartPoint c x)) at hb
      simpa only [AlgEquiv.symm_apply_apply] using (hb.symm.map e.symm)
    let b' : Subalgebra.centralizer S {(1 : S) ⊗ₜ[F] chartPoint c x} :=
      ⟨e.symm b, by
        simpa only [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton] using h.eq⟩
    refine ⟨f.symm b', ?_⟩
    rw [tensorEvaluation_eq]
    change e (f (f.symm b')).val = b
    rw [AlgEquiv.apply_symm_apply, show b'.val = e.symm b from rfl, AlgEquiv.apply_symm_apply]

variable {T : Type*} [CommRing T] [Algebra F T]

private def coordinatesMap (f : S →ₐ[F] T) :
    UpperExtensionMatrices E K n p S × S →ₐ[F] UpperExtensionMatrices E K n p T × T :=
  (AlgHom.pi fun q => ((Algebra.TensorProduct.map (AlgHom.id F (Completion q)) f).mapMatrix).comp
    (Pi.evalAlgHom F _ q)).prodMap f

private theorem tensorEvaluation_natural
    (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable) (f : S →ₐ[F] T)
    (z : S ⊗[F] RegularChartAlgebra c x) :
    coordinatesMap (E := E) (K := K) (n := n) S f (tensorEvaluation c x S hx z) =
      tensorEvaluation c x T hx (Algebra.TensorProduct.map f (AlgHom.id F _) z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorEvaluation_tmul,
      tensorEvaluation_tmul]
    let a := evaluation c x (unshrink c x b)
    apply Prod.ext
    · funext q
      ext i j
      change Algebra.TensorProduct.map (AlgHom.id F (Completion q)) f
        ((tensorChart S (s ⊗ₜ[F] a)).1 q i j) = (tensorChart T (f s ⊗ₜ[F] a)).1 q i j
      rw [tensorChart_fst_tmul, tensorChart_fst_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
    · change f ((tensorChart S (s ⊗ₜ[F] a)).2) = (tensorChart T (f s ⊗ₜ[F] a)).2
      rw [tensorChart_snd_tmul, tensorChart_snd_tmul, map_smul]

variable [Algebra ℚ S] [IsScalarTower ℚ F S] [Algebra ℚ T] [IsScalarTower ℚ F T]
variable (hsplit : IsSplitAbovePrime E K p)

private def chartUnits :
    σ.rationalInvolution.Points S ≃* (UpperExtensionMatrices E K n p S × S)ˣ :=
  (extensionPointsEquiv c S hsplit).trans MulEquiv.prodUnits.symm

private theorem chartUnits_basePointsMap :
    (chartUnits c S hsplit (basePointsMap S x)).val =
      tensorChart (E := E) (K := K) (n := n) (p := p) S (1 ⊗ₜ[F] chartPoint c x) := by
  apply Prod.ext
  · funext q
    ext i j
    change ((extensionPointsEquiv c S hsplit (basePointsMap S x)).1.val q) i j = _
    rw [extensionPointsEquiv_basePointsMap, Matrix.map_apply, tensorChart_fst_tmul]
    rfl
  · rw [tensorChart_snd_tmul, Algebra.smul_def, mul_one]
    rfl

private theorem chartUnits_natural (f : S →ₐ[F] T) (g : σ.rationalInvolution.Points S) :
    (chartUnits c T hsplit (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) g)).val =
      coordinatesMap (E := E) (K := K) (n := n) S f (chartUnits c S hsplit g).val := by
  apply Prod.ext
  · funext q
    exact extensionPointsEquiv_pointsMap_fst c S hsplit f g q
  · exact extensionPointsEquiv_pointsMap_snd c S hsplit f g

end ScalarExtension

section AffineTests

set_option hygiene false in
local notation "F" => BaseField p
local notation "Test" p => CommAlgCat (CommRingCat.of (BaseField p))

private theorem mem_range_units_map {B P : Type*} [Monoid B] [Monoid P]
    (f : B →* P) (hf : Function.Injective f) {a : P}
    (hr : ∀ b, b ∈ Set.range f ↔ Commute b a) (y : Pˣ) :
    y ∈ Set.range (Units.map f) ↔ Commute y.val a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (hr _).mp ⟨b.val, rfl⟩
  · intro hy
    obtain ⟨b, hb⟩ := (hr _).mpr hy
    obtain ⟨b', hb'⟩ := (hr _).mpr hy.units_inv_left
    let u : Bˣ := ⟨b, b', hf (by rw [map_mul, hb, hb', Units.mul_inv, map_one]),
      hf (by rw [map_mul, hb', hb, Units.inv_mul, map_one])⟩
    exact ⟨u, Units.ext hb⟩

private def testTensor (R : Test p) :
    RegularChartAlgebra c x ⊗[F] R ≃ₐ[F] (F ⊗[F] R) ⊗[F] RegularChartAlgebra c x :=
  (Algebra.TensorProduct.comm F _ _).trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.lid F R).symm AlgEquiv.refl)

private theorem testTensor_natural {R R' : Test p} (f : R ⟶ R')
    (z : RegularChartAlgebra c x ⊗[F] R) :
    testTensor c x R' (Algebra.TensorProduct.map (AlgHom.id F _) f.hom z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id F F) f.hom)
        (AlgHom.id F _) (testTensor c x R z) := by
  induction z using TensorProduct.inductionOn with
  | tmul => rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

variable (hsplit : IsSplitAbovePrime E K p)
variable (hx : ∀ q, ((chartPoint c x).1 q).charpoly.Separable)

private def testEvaluation (R : Test p) :
    RegularChartAlgebra c x ⊗[F] R →ₐ[F] UpperExtensionMatrices E K n p (F ⊗[F] R) × (F ⊗[F] R) :=
  (tensorEvaluation c x (F ⊗[F] R) hx).comp (testTensor c x R).toAlgHom

private theorem testEvaluation_injective (R : Test p) :
    Function.Injective (testEvaluation c x hx R) :=
  (tensorEvaluation_injective c x (F ⊗[F] R) hx).comp (testTensor c x R).injective

private theorem mem_range_testEvaluation_units (R : Test p)
    (g : σ.rationalInvolution.Points (F ⊗[F] R)) :
    chartUnits c (F ⊗[F] R) hsplit g ∈ Set.range (Units.map (testEvaluation c x hx R).toMonoidHom) ↔
      g ∈ centralizerOn (p := p) (AlgHom.id F F) x R := by
  let e := chartUnits c (F ⊗[F] R) hsplit
  rw [mem_range_units_map _ (testEvaluation_injective c x hx R)
    (a := (e (basePointsMap (F ⊗[F] R) x)).val)]
  · rw [mem_centralizerOn_id_iff]
    change Commute (e g).val (e (basePointsMap (F ⊗[F] R) x)).val ↔ _
    constructor
    · intro h
      show g * basePointsMap (F ⊗[F] R) x = basePointsMap (F ⊗[F] R) x * g
      apply e.injective
      rw [map_mul, map_mul]
      exact Units.ext h.eq
    · intro h
      exact ((h.map e).map (Units.coeHom _))
  · intro b
    change _ ↔ Commute b (chartUnits c (F ⊗[F] R) hsplit (basePointsMap (F ⊗[F] R) x)).val
    rw [chartUnits_basePointsMap]
    change b ∈ Set.range ((tensorEvaluation c x (F ⊗[F] R) hx) ∘ (testTensor c x R)) ↔ _
    rw [Set.range_comp, (testTensor c x R).surjective.range_eq, Set.image_univ]
    exact mem_range_tensorEvaluation c x (F ⊗[F] R) hx b

private def testPointsEquiv (R : Test p) :
    (RegularChartAlgebra c x ⊗[F] R)ˣ ≃* centralizerOn (p := p) (AlgHom.id F F) x R := by
  let e := chartUnits c (F ⊗[F] R) hsplit
  let f := Units.map (testEvaluation c x hx R).toMonoidHom
  let g := e.symm.toMonoidHom.comp f
  let m := g.codRestrict (centralizerOn (p := p) (AlgHom.id F F) x R) fun z => by
    apply (mem_range_testEvaluation_units c x hsplit hx R _).mp
    exact ⟨z, (e.apply_symm_apply (f z)).symm⟩
  refine MulEquiv.ofBijective m ⟨fun _ _ h => Units.map_injective (testEvaluation_injective c x hx R)
    (e.symm.injective (congrArg Subtype.val h)), ?_⟩
  intro y
  obtain ⟨z, hz⟩ := (mem_range_testEvaluation_units c x hsplit hx R y.val).mpr y.property
  exact ⟨z, Subtype.ext (e.symm_apply_eq.mpr hz)⟩

private theorem testPointsEquiv_coordinates (R : Test p)
    (z : (RegularChartAlgebra c x ⊗[F] R)ˣ) :
    (chartUnits c (F ⊗[F] R) hsplit (testPointsEquiv c x hsplit hx R z).val).val =
      testEvaluation c x hx R z.val := by
  change ((chartUnits c (F ⊗[F] R) hsplit) ((chartUnits c (F ⊗[F] R) hsplit).symm
    (Units.map (testEvaluation c x hx R).toMonoidHom z))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Ordinary regular centralizers are represented by the finite étale unit group
of the upper matrix commutants and the multiplier. -/
def regularChartCentralizerModel :
    CentralizerModel (p := p) (AlgHom.id F F) x where
  group := WeilGm.groupScheme (CommRingCat.of F) (RegularChartAlgebra c x)
  affine := by
    change IsAffine (Spec _)
    infer_instance
  reductive := by
    have := regularChartAlgebra_etale c x hx
    exact (isTorus_weilGm_of_etale F (RegularChartAlgebra c x)).isConnectedReductive_of_fieldSplitting
  points R := (WeilGm.affineUnitsEquiv (CommRingCat.of F) (RegularChartAlgebra c x) R).trans
    (testPointsEquiv c x hsplit hx R)
  naturality {R R'} f z := by
    apply (chartUnits c (F ⊗[F] R') hsplit).injective
    apply Units.ext
    rw [chartUnits_natural, MulEquiv.trans_apply, MulEquiv.trans_apply, testPointsEquiv_coordinates,
      testPointsEquiv_coordinates, WeilGm.affineUnitsEquiv_naturality]
    change testEvaluation c x hx R'
      (Algebra.TensorProduct.map (AlgHom.id F _) f.hom
        (WeilGm.affineUnitsEquiv (CommRingCat.of F) (RegularChartAlgebra c x) R z).val) =
      coordinatesMap (E := E) (K := K) (n := n) (F ⊗[F] R)
        (Algebra.TensorProduct.map (AlgHom.id F F) f.hom)
        (testEvaluation c x hx R (WeilGm.affineUnitsEquiv (CommRingCat.of F)
          (RegularChartAlgebra c x) R z).val)
    simp only [testEvaluation, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [testTensor_natural c x f]
    exact (tensorEvaluation_natural c x _ hx _ _).symm

/-- The torus representing the regular chart centralizer, with its adjoint action. -/
def regularChartQuasiSplitCentralizer : QuasiSplitCentralizer p := by
  have := regularChartAlgebra_etale c x hx
  let G := WeilGm.groupScheme (CommRingCat.of F) (RegularChartAlgebra c x)
  have : IsCommMonObj G.X := WeilGm.isCommMonObj _ _
  exact QuasiSplitCentralizer.ofGroup G (isQuasiSplit_of_commutative G
    (isTorus_weilGm_of_etale F (RegularChartAlgebra c x)).isConnectedReductive_of_fieldSplitting)

end AffineTests

end Langlands.Shimura.KottwitzLocal
