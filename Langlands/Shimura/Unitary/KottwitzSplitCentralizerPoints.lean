import Langlands.Shimura.Unitary.KottwitzSplitTwistedCentralizerChart
import Langlands.Shimura.Unitary.KottwitzSplitTracePairing
import Langlands.Shimura.Unitary.TwistedCentralizerBaseChange
import Langlands.GroupScheme.AffinePoints
import Langlands.BaseChange.TwistedCharacter.CyclicAssociatedCentralizerAlgebras

/-! # Centralizer model points on split charts -/

noncomputable section

open CategoryTheory IsDedekindDomain NumberField
open scoped TensorProduct CategoryTheory.MonObj
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.BaseChange TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n) (h : IsSplitAbovePrime E K p)

set_option hygiene false in
local notation "F" => BaseField p
set_option hygiene false in
local notation "B[" S "]" => UpperExtensionMatrices E K n p S × S

section TensorChart

variable {S T R R' : Type*} [CommRing S] [CommRing T] [CommRing R] [CommRing R']
variable [Algebra F S] [Algebra F T] [Algebra F R] [Algebra F R']

private def chartCoefficientMap (f : S →ₐ[F] T) : B[S] →ₐ[F] B[T] :=
  AlgHom.prodMap
    (AlgHom.pi fun q : UpperPlace E K p => ((Algebra.TensorProduct.map
        (AlgHom.id F (q.1.1.adicCompletion K)) f).mapMatrix).comp (Pi.evalAlgHom F _ q)) f

private def chartTensorEquiv (S R : Type*) [CommRing S] [CommRing R]
    [Algebra F S] [Algebra F R] : R ⊗[F] B[S] ≃ₐ[F] B[S ⊗[F] R] := by
  classical
  exact (Algebra.TensorProduct.prodRight F F R (UpperExtensionMatrices E K n p S) S).trans
    (AlgEquiv.prodCongr
      ((Algebra.TensorProduct.piRight F F R (fun q : UpperPlace E K p =>
        Matrix (Fin n) (Fin n) (q.1.1.adicCompletion K ⊗[F] S))).trans
        (AlgEquiv.piCongrRight fun q =>
          (tensorMatrixEquiv (m := Fin n) F (q.1.1.adicCompletion K ⊗[F] S) R).trans
            (((Algebra.TensorProduct.comm F R (q.1.1.adicCompletion K ⊗[F] S)).trans
              (Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) S R)).mapMatrix)))
      (Algebra.TensorProduct.comm F R S))

private theorem chartTensorEquiv_tmul_fst (r : R) (z : B[S])
    (q : UpperPlace E K p) (i j : Fin n) :
    (chartTensorEquiv S R (r ⊗ₜ[F] z)).1 q i j =
      Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) S R (z.1 q i j ⊗ₜ[F] r) := by
  change Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) S R
    (Algebra.TensorProduct.comm F R _
      (tensorMatrixEquiv F (q.1.1.adicCompletion K ⊗[F] S) R (r ⊗ₜ[F] z.1 q) i j)) = _
  rw [tensorMatrixEquiv_tmul, Algebra.TensorProduct.comm_tmul]

private theorem chartTensorEquiv_tmul_snd (r : R) (z : B[S]) :
    (chartTensorEquiv S R (r ⊗ₜ[F] z)).2 = z.2 ⊗ₜ[F] r := rfl

private theorem chartTensorEquiv_natural (g : S →ₐ[F] T) (f : R →ₐ[F] R')
    (z : R ⊗[F] B[S]) :
    chartCoefficientMap (Algebra.TensorProduct.map g f) (chartTensorEquiv S R z) =
      chartTensorEquiv T R' (Algebra.TensorProduct.map f (chartCoefficientMap g) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r z =>
    rw [Algebra.TensorProduct.map_tmul]
    refine Prod.ext (funext fun q => Matrix.ext fun i j => ?_) ?_
    · change Algebra.TensorProduct.map (AlgHom.id F (q.1.1.adicCompletion K))
          (Algebra.TensorProduct.map g f) ((chartTensorEquiv S R (r ⊗ₜ[F] z)).1 q i j) =
        (chartTensorEquiv T R' (f r ⊗ₜ[F] chartCoefficientMap g z)).1 q i j
      rw [chartTensorEquiv_tmul_fst, chartTensorEquiv_tmul_fst]
      change Algebra.TensorProduct.map (AlgHom.id F (q.1.1.adicCompletion K))
          (Algebra.TensorProduct.map g f)
          (Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) S R (z.1 q i j ⊗ₜ[F] r)) =
        Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) T R'
          (Algebra.TensorProduct.map (AlgHom.id F (q.1.1.adicCompletion K)) g (z.1 q i j) ⊗ₜ[F] f r)
      generalize z.1 q i j = a
      induction a using TensorProduct.inductionOn with
      | tmul a s => simp
      | add a b ha hb => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) ha hb
    · change Algebra.TensorProduct.map g f ((chartTensorEquiv S R (r ⊗ₜ[F] z)).2) =
        (chartTensorEquiv T R' (f r ⊗ₜ[F] chartCoefficientMap g z)).2
      rw [chartTensorEquiv_tmul_snd, chartTensorEquiv_tmul_snd, Algebra.TensorProduct.map_tmul]
      rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

private theorem chartTensorEquiv_one_tmul (z : B[S]) :
    chartTensorEquiv S R (1 ⊗ₜ[F] z) =
      chartCoefficientMap (Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] R) z := by
  refine Prod.ext (funext fun q => Matrix.ext fun i j => ?_) ?_
  · rw [chartTensorEquiv_tmul_fst]
    change Algebra.TensorProduct.assoc F F F (q.1.1.adicCompletion K) S R
        (z.1 q i j ⊗ₜ[F] (1 : R)) =
      Algebra.TensorProduct.map (AlgHom.id F (q.1.1.adicCompletion K))
        Algebra.TensorProduct.includeLeft (z.1 q i j)
    generalize z.1 q i j = a
    induction a using TensorProduct.inductionOn with
    | tmul a s => rfl
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  · exact chartTensorEquiv_tmul_snd _ _

private theorem chartCoefficientMap_id :
    chartCoefficientMap (AlgHom.id F S) = AlgHom.id F (B[S]) := by
  apply AlgHom.ext
  intro z
  refine Prod.ext (funext fun q => Matrix.ext fun i j => ?_) rfl
  change Algebra.TensorProduct.map (AlgHom.id F (q.1.1.adicCompletion K)) (AlgHom.id F S)
    (z.1 q i j) = z.1 q i j
  rw [Algebra.TensorProduct.map_id]
  rfl

private def chartCoefficientEquiv (e : S ≃ₐ[F] T) : B[S] ≃ₐ[F] B[T] :=
  AlgEquiv.prodCongr (AlgEquiv.piCongrRight fun q : UpperPlace E K p =>
    (Algebra.TensorProduct.congr (AlgEquiv.refl : q.1.1.adicCompletion K ≃ₐ[F] _) e).mapMatrix) e

private theorem chartCoefficientMap_comp {U : Type*} [CommRing U] [Algebra F U]
    (g : T →ₐ[F] U) (f : S →ₐ[F] T) :
    chartCoefficientMap (E := E) (K := K) (n := n) (p := p) (g.comp f) =
      (chartCoefficientMap g).comp (chartCoefficientMap f) := by
  apply AlgHom.ext
  intro z
  refine Prod.ext (funext fun q => Matrix.ext fun i j => ?_) rfl
  let a := AlgHom.id F (q.1.1.adicCompletion K)
  change Algebra.TensorProduct.map a (g.comp f) (z.1 q i j) =
    Algebra.TensorProduct.map a g (Algebra.TensorProduct.map a f (z.1 q i j))
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

end TensorChart

section Points

variable (S : Type*) [CommRing S] [Algebra F S] [Algebra ℚ S] [IsScalarTower ℚ F S]

private def chartPointUnits : σ.rationalInvolution.Points S ≃* (B[S])ˣ :=
  (extensionPointsEquiv c S h).trans MulEquiv.prodUnits.symm

private theorem chartPointUnits_natural {T : Type*} [CommRing T] [Algebra F T]
    [Algebra ℚ T] [IsScalarTower ℚ F T] (f : S →ₐ[F] T)
    (g : σ.rationalInvolution.Points S) :
    chartPointUnits c h T (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) g) =
      Units.map (chartCoefficientMap f).toMonoidHom (chartPointUnits c h S g) := by
  apply Units.ext
  exact Prod.ext (funext fun q => extensionPointsEquiv_pointsMap_fst c S h f g q)
    (extensionPointsEquiv_pointsMap_snd c S h f g)

private def tensorChartPointUnits (R : CommAlgCat (CommRingCat.of F)) :
    σ.rationalInvolution.Points (S ⊗[F] R) ≃* (R ⊗[F] B[S])ˣ :=
  (chartPointUnits c h (S ⊗[F] R)).trans
    (Units.mapEquiv (chartTensorEquiv (E := E) (K := K) (n := n) (p := p) S R).symm.toMulEquiv)

private theorem tensorChartPointUnits_map {T : Type*} [CommRing T] [Algebra F T]
    [Algebra ℚ T] [IsScalarTower ℚ F T] {R R' : CommAlgCat (CommRingCat.of F)}
    (g : S →ₐ[F] T) (f : R →ₐ[F] R') (z : σ.rationalInvolution.Points (S ⊗[F] R)) :
    tensorChartPointUnits c h T R'
        (σ.rationalInvolution.pointsMap ((Algebra.TensorProduct.map g f).restrictScalars ℚ) z) =
      Units.map (Algebra.TensorProduct.map f (chartCoefficientMap g)).toMonoidHom
        (tensorChartPointUnits c h S R z) := by
  apply Units.ext
  let e := chartTensorEquiv (E := E) (K := K) (n := n) (p := p) S R
  let e' := chartTensorEquiv (E := E) (K := K) (n := n) (p := p) T R'
  apply e'.injective
  change e' (e'.symm (chartPointUnits c h (T ⊗[F] R')
      (σ.rationalInvolution.pointsMap ((Algebra.TensorProduct.map g f).restrictScalars ℚ) z)).val) =
    e' (Algebra.TensorProduct.map f (chartCoefficientMap g) (e.symm (chartPointUnits c h _ z).val))
  rw [AlgEquiv.apply_symm_apply]
  have compare := chartTensorEquiv_natural g f (e.symm (chartPointUnits c h _ z).val)
  change chartCoefficientMap (Algebra.TensorProduct.map g f)
      (e (e.symm (chartPointUnits c h _ z).val)) =
    e' (Algebra.TensorProduct.map f (chartCoefficientMap g) (e.symm (chartPointUnits c h _ z).val))
    at compare
  rw [AlgEquiv.apply_symm_apply] at compare
  rw [← compare]
  exact congrArg Units.val (chartPointUnits_natural c h _ (Algebra.TensorProduct.map g f) z)

private theorem tensorChartPointUnits_include (R : CommAlgCat (CommRingCat.of F))
    (x : σ.rationalInvolution.Points S) :
    tensorChartPointUnits c h S R
        (σ.rationalInvolution.pointsMap
          ((Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] R).restrictScalars ℚ) x) =
      Units.map (Algebra.TensorProduct.includeRight : B[S] →ₐ[F] R ⊗[F] B[S]).toMonoidHom
        (chartPointUnits c h S x) := by
  apply Units.ext
  let e := chartTensorEquiv (E := E) (K := K) (n := n) (p := p) S R
  let f : S →ₐ[F] S ⊗[F] R := Algebra.TensorProduct.includeLeft
  apply e.injective
  change e (e.symm (chartPointUnits c h _ (σ.rationalInvolution.pointsMap (f.restrictScalars ℚ) x)).val) =
    e (1 ⊗ₜ[F] (chartPointUnits c h S x).val)
  rw [AlgEquiv.apply_symm_apply]
  have compare : e (1 ⊗ₜ[F] (chartPointUnits c h S x).val) =
      chartCoefficientMap f (chartPointUnits c h S x).val :=
    chartTensorEquiv_one_tmul _
  rw [compare]
  exact congrArg Units.val (chartPointUnits_natural c h S f x)

end Points

private theorem tensorUnitsMap_comm {X Y : Type*} [Ring X] [Ring Y] [Algebra F X] [Algebra F Y]
    {R R' : CommAlgCat (CommRingCat.of F)} (f : R →ₐ[F] R') (a : X →ₐ[F] Y)
    (z : (R ⊗[F] X)ˣ) :
    Units.map (Algebra.TensorProduct.map (AlgHom.id F R') a).toMonoidHom
        (Units.map (Algebra.TensorProduct.map f (AlgHom.id F X)).toMonoidHom z) =
      Units.map (Algebra.TensorProduct.map f (AlgHom.id F Y)).toMonoidHom
        (Units.map (Algebra.TensorProduct.map (AlgHom.id F R) a).toMonoidHom z) := by
  apply Units.ext
  have compare :
      (Algebra.TensorProduct.map (AlgHom.id F R') a).comp
          (Algebra.TensorProduct.map f (AlgHom.id F X)) =
        (Algebra.TensorProduct.map f (AlgHom.id F Y)).comp
          (Algebra.TensorProduct.map (AlgHom.id F R) a) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp, AlgHom.comp_id]
  exact congrArg (fun φ : R ⊗[F] X →ₐ[F] R' ⊗[F] Y => φ z.val) compare

section Model

variable {S : Type*} [Field S] [Algebra F S] [Algebra ℚ S] [IsScalarTower ℚ F S]
variable (τ : S →ₐ[F] S) (Φ : B[S] ≃ₐ[F] B[S])
variable (hΦ : Φ.toAlgHom = chartCoefficientMap τ)
variable (x : σ.rationalInvolution.Points S)

private abbrev chartTwistedAlgebra :=
  twistedCentralizerSubalgebra Φ (chartPointUnits c h S x).val

private def centralizerOnChartAt (R : CommAlgCat (CommRingCat.of F)) :
    centralizerOn τ x R ≃*
      (twistedCentralizerSubalgebra (baseChangeAlgEquiv R Φ)
        ((1 : R) ⊗ₜ[F] (chartPointUnits c h S x).val))ˣ := by
  let g := σ.rationalInvolution.pointsMap
    ((Algebra.TensorProduct.includeLeft : S →ₐ[F] S ⊗[F] R).restrictScalars ℚ) x
  let u := Units.map (Algebra.TensorProduct.includeRight : B[S] →ₐ[F] R ⊗[F] B[S]).toMonoidHom
    (chartPointUnits c h S x)
  let φ := Units.map (baseChangeAlgEquiv R Φ).toAlgHom.toMonoidHom
  have compare (z : σ.rationalInvolution.Points (S ⊗[F] R)) :
      tensorChartPointUnits c h S R (σ.rationalInvolution.pointsMap
          ((Algebra.TensorProduct.map τ (AlgHom.id F R)).restrictScalars ℚ) z) =
        φ (tensorChartPointUnits c h S R z) := by
    rw [tensorChartPointUnits_map]
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id F R) (chartCoefficientMap τ)
        (tensorChartPointUnits c h S R z).val =
      Algebra.TensorProduct.map (AlgHom.id F R) Φ.toAlgHom (tensorChartPointUnits c h S R z).val
    rw [hΦ]
  have hg : tensorChartPointUnits c h S R g = u := tensorChartPointUnits_include c h S R x
  exact (twistedCentralizerMulEquiv (tensorChartPointUnits c h S R) _ φ compare g).trans
    ((MulEquiv.subgroupCongr (congrArg (twistedCentralizer φ) hg)).trans
      (twistedCentralizerUnitsEquiv (baseChangeAlgEquiv R Φ) u))

private def centralizerOnChart (R : CommAlgCat (CommRingCat.of F)) :
    centralizerOn τ x R ≃* (R ⊗[F] chartTwistedAlgebra c h Φ x)ˣ :=
  (centralizerOnChartAt c h τ Φ hΦ x R).trans
    (Units.mapEquiv (twistedCentralizerBaseChangeEquiv R Φ
      (chartPointUnits c h S x).val).symm.toMulEquiv)

private theorem centralizerOnChart_val (R : CommAlgCat (CommRingCat.of F))
    (z : centralizerOn τ x R) :
    twistedCentralizerBaseChangeHom R Φ (chartPointUnits c h S x).val
        (centralizerOnChart c h τ Φ hΦ x R z).val =
      (tensorChartPointUnits c h S R z.val).val := by
  rw [← twistedCentralizerBaseChangeEquiv_apply]
  let e := twistedCentralizerBaseChangeEquiv R Φ (chartPointUnits c h S x).val
  let z' := (centralizerOnChartAt c h τ Φ hΦ x R z).val
  exact congrArg Subtype.val (e.apply_symm_apply z')

private def modelChartUnits (I : CentralizerModel τ x)
    (R : CommAlgCat (CommRingCat.of F)) :
    I.group.affinePoints R ≃* (R ⊗[F] chartTwistedAlgebra c h Φ x)ˣ :=
  (I.points R).trans (centralizerOnChart c h τ Φ hΦ x R)

set_option maxHeartbeats 600000 in
private theorem modelChartUnits_natural (I : CentralizerModel τ x)
    {R R' : CommAlgCat (CommRingCat.of F)} (f : R ⟶ R') (z : I.group.affinePoints R) :
    modelChartUnits c h τ Φ hΦ x I R' (I.group.affinePointMap f z) =
      Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id F (chartTwistedAlgebra c h Φ x))).toMonoidHom
        (modelChartUnits c h τ Φ hΦ x I R z) := by
  apply Units.ext
  apply twistedCentralizerBaseChangeHom_injective R' Φ (chartPointUnits c h S x).val
  let a := (chartTwistedAlgebra c h Φ x).val
  let y := centralizerOnChart c h τ Φ hΦ x R (I.points R z)
  change twistedCentralizerBaseChangeHom R' Φ (chartPointUnits c h S x).val
      (centralizerOnChart c h τ Φ hΦ x R' (I.points R' (I.group.affinePointMap f z))).val =
    (Units.map (Algebra.TensorProduct.map (AlgHom.id F R') a).toMonoidHom
      (Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id F (chartTwistedAlgebra c h Φ x))).toMonoidHom
        y)).val
  have compare :
      (I.points R' (I.group.affinePointMap f z)).val =
        σ.rationalInvolution.pointsMap
          ((Algebra.TensorProduct.map (AlgHom.id F S) f.hom).restrictScalars ℚ) (I.points R z).val :=
    I.naturality f z
  rw [centralizerOnChart_val c h τ Φ hΦ x R', compare,
    tensorChartPointUnits_map c h S (AlgHom.id F S) f.hom, chartCoefficientMap_id,
    tensorUnitsMap_comm f.hom a y]
  rw [Units.coe_map, Units.coe_map]
  change Algebra.TensorProduct.map f.hom (AlgHom.id F (B[S]))
      (tensorChartPointUnits c h S R (I.points R z).val).val =
    Algebra.TensorProduct.map f.hom (AlgHom.id F (B[S]))
      (twistedCentralizerBaseChangeHom R Φ (chartPointUnits c h S x).val y.val)
  exact congrArg (Algebra.TensorProduct.map f.hom (AlgHom.id F (B[S])))
    (centralizerOnChart_val c h τ Φ hΦ x R (I.points R z)).symm

end Model

section Ordinary

private def baseChartAmbientEquiv : (UpperMatrices E K n p × F) ≃ₐ[F] B[F] :=
  AlgEquiv.prodCongr (AlgEquiv.piCongrRight fun q : UpperPlace E K p =>
    (Algebra.TensorProduct.rid F F (q.1.1.adicCompletion K)).symm.mapMatrix) AlgEquiv.refl

private theorem baseChartAmbientEquiv_units (x : LocalPoints σ (rationalPrimePlace p)) :
    baseChartAmbientEquiv (chartUnitsEquiv c h x).val = (chartPointUnits c h F x).val := by
  change baseChartAmbientEquiv (chartUnitsEquiv c h x).val =
    ((extensionSplitting c F h).projection (x.1.1 : F ⊗[ℚ] A), (x.1.2 : F))
  rw [chartUnitsEquiv_val, extensionSplitting_projection_baseField]
  rfl

/-- Scalar extension of the ordinary chart algebra, with coefficients in the right tensor
factor of each completed-place matrix entry. -/
def baseChartScalarExtensionEquiv (S : Type*) [CommRing S] [Algebra F S] :
    S ⊗[F] (UpperMatrices E K n p × F) ≃ₐ[F] B[S] :=
  (Algebra.TensorProduct.congr AlgEquiv.refl baseChartAmbientEquiv).trans
    ((chartTensorEquiv F S).trans (chartCoefficientEquiv (Algebra.TensorProduct.lid F S)))

/-- The scalar extension comparison sends the base chart value of a point to the chart
value of the scalar-extended point. -/
theorem baseChartScalarExtensionEquiv_one_tmul (S : Type*) [CommRing S] [Algebra F S]
    [Algebra ℚ S] [IsScalarTower ℚ F S] (x : LocalPoints σ (rationalPrimePlace p)) :
    baseChartScalarExtensionEquiv S ((1 : S) ⊗ₜ[F] (chartUnitsEquiv c h x).val) =
      (chartPointUnits c h S
        (σ.rationalInvolution.pointsMap ((Algebra.ofId F S).restrictScalars ℚ) x)).val := by
  let e := Algebra.TensorProduct.lid F S
  let i : F →ₐ[F] F ⊗[F] S := Algebra.TensorProduct.includeLeft
  change chartCoefficientMap e.toAlgHom (chartTensorEquiv F S
      ((1 : S) ⊗ₜ[F] baseChartAmbientEquiv (chartUnitsEquiv c h x).val)) = _
  rw [chartTensorEquiv_one_tmul, baseChartAmbientEquiv_units]
  change chartCoefficientMap e.toAlgHom (chartCoefficientMap i (chartPointUnits c h F x).val) = _
  rw [← AlgHom.comp_apply, ← chartCoefficientMap_comp]
  have compare : e.toAlgHom.comp i = Algebra.ofId F S := by
    apply AlgHom.ext
    intro a
    change e (a ⊗ₜ[F] (1 : S)) = algebraMap F S a
    exact (Algebra.TensorProduct.lid_tmul a (1 : S)).trans (Algebra.algebraMap_eq_smul_one a).symm
  rw [compare]
  exact (congrArg Units.val (chartPointUnits_natural c h F (Algebra.ofId F S) x)).symm

private def baseChartCentralizerEquiv (x : LocalPoints σ (rationalPrimePlace p)) :
    chartCentralizerAlgebra c h x ≃ₐ[F] chartTwistedAlgebra c h AlgEquiv.refl x := by
  refine (Langlands.BaseChange.elementCentralizerCongr baseChartAmbientEquiv
    (chartUnitsEquiv c h x).val).trans
    (Subalgebra.equivOfEq _ _ ?_)
  rw [baseChartAmbientEquiv_units]
  ext z
  simp [chartTwistedAlgebra, mem_twistedCentralizerSubalgebra, Subalgebra.mem_centralizer_iff]

/-- The ordinary split-chart centralizer model on affine tests is the unit group of the
scalar extension of the chart commutant. -/
def ordinaryChartModelUnits (x : LocalPoints σ (rationalPrimePlace p))
    (I : CentralizerModel (AlgHom.id F F) x) (R : CommAlgCat (CommRingCat.of F)) :
    I.group.affinePoints R ≃* (R ⊗[F] chartCentralizerAlgebra c h x)ˣ :=
  (modelChartUnits c h (AlgHom.id F F) AlgEquiv.refl chartCoefficientMap_id.symm x I R).trans
    (Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[F] R)
      (baseChartCentralizerEquiv c h x).symm).toMulEquiv)

set_option maxHeartbeats 600000 in
/-- The ordinary split-chart comparison respects extension of the affine test coefficients. -/
theorem ordinaryChartModelUnits_natural (x : LocalPoints σ (rationalPrimePlace p))
    (I : CentralizerModel (AlgHom.id F F) x) {R R' : CommAlgCat (CommRingCat.of F)}
    (f : R ⟶ R') (z : I.group.affinePoints R) :
    ordinaryChartModelUnits c h x I R' (I.group.affinePointMap f z) =
      Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id F (chartCentralizerAlgebra c h x))).toMonoidHom
        (ordinaryChartModelUnits c h x I R z) := by
  let a := (baseChartCentralizerEquiv c h x).symm.toAlgHom
  let e := modelChartUnits c h (AlgHom.id F F) AlgEquiv.refl chartCoefficientMap_id.symm x I
  change Units.map (Algebra.TensorProduct.map (AlgHom.id F R') a).toMonoidHom
      (e R' (I.group.affinePointMap f z)) =
    Units.map (Algebra.TensorProduct.map f.hom (AlgHom.id F (chartCentralizerAlgebra c h x))).toMonoidHom
      (Units.map (Algebra.TensorProduct.map (AlgHom.id F R) a).toMonoidHom (e R z))
  have compare : e R' (I.group.affinePointMap f z) =
      Units.map (Algebra.TensorProduct.map f.hom
        (AlgHom.id F (chartTwistedAlgebra c h AlgEquiv.refl x))).toMonoidHom (e R z) :=
    modelChartUnits_natural c h (AlgHom.id F F) AlgEquiv.refl chartCoefficientMap_id.symm x I f z
  exact (congrArg (Units.map (Algebra.TensorProduct.map (AlgHom.id F R') a).toMonoidHom) compare).trans
    (tensorUnitsMap_comm f.hom a (e R z))

end Ordinary

section Frobenius

variable {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {c} (D : TestDatum.{u, v, w, uU} c θ nfun j)

local instance chartPointsPadicCharZero (P : PadicField.{uU} p) : CharZero P.Carrier :=
  Algebra.charZero_of_charZero (Padic p) P.Carrier

local instance chartPointsExtensionAlgebra : Algebra F D.extension.field.Carrier := D.extensionAlgebra

local instance chartPointsExtensionScalarTower : IsScalarTower ℚ F D.extension.field.Carrier :=
  D.extensionScalarTower

private theorem chartFrobenius_toAlgHom :
    (chartFrobenius D).toAlgHom = chartCoefficientMap D.extensionFrobenius := by
  apply AlgHom.ext
  intro z
  refine Prod.ext (funext fun q => Matrix.ext fun i j => ?_) rfl
  exact (map_extensionFrobenius_eq D q.1 (z.1 q i j)).symm

/-- The degree-th power of the split-chart Frobenius is the identity. -/
theorem chartFrobenius_pow_eq_one :
    chartFrobenius D ^ (localDegree p θ nfun * j) = 1 := by
  let S := D.extension.field.Carrier
  let lift : (S ≃ₐ[F] S) →* (B[S] ≃ₐ[F] B[S]) :=
    { toFun := chartCoefficientEquiv
      map_one' := AlgEquiv.coe_toAlgHom_injective chartCoefficientMap_id
      map_mul' := fun g f => AlgEquiv.coe_toAlgHom_injective (chartCoefficientMap_comp g.toAlgHom f.toAlgHom) }
  have compare : lift D.extensionFrobeniusEquiv = chartFrobenius D :=
    AlgEquiv.coe_toAlgHom_injective (chartFrobenius_toAlgHom D).symm
  rw [← compare, ← map_pow, D.isCyclicAlgebra_extensionFrobeniusEquiv.pow_eq_one, map_one]

/-- The chart value of an extended point under the algebra scalar extension comparison. -/
theorem baseChartScalarExtensionEquiv_extendPoints (x : LocalPoints σ (rationalPrimePlace p)) :
    baseChartScalarExtensionEquiv D.extension.field.Carrier
      (1 ⊗ₜ[F] (chartUnitsEquiv c h x).val) =
      (extensionChartUnitsEquiv D h (D.extendPoints x)).val :=
  baseChartScalarExtensionEquiv_one_tmul c h D.extension.field.Carrier x

/-- The twisted split-chart centralizer model on affine tests is the unit group of the
scalar extension of the twisted chart centralizer algebra. -/
def twistedChartModelUnits (δ : D.ExtensionPoints) (I : CentralizerModel D.extensionFrobenius δ)
    (R : CommAlgCat (CommRingCat.of F)) :
    I.group.affinePoints R ≃* (R ⊗[F] twistedChartCentralizerAlgebra D h δ)ˣ :=
  modelChartUnits c h D.extensionFrobenius (chartFrobenius D) (chartFrobenius_toAlgHom D) δ I R

set_option maxHeartbeats 600000 in
/-- The twisted split-chart comparison respects extension of the affine test coefficients. -/
theorem twistedChartModelUnits_natural (δ : D.ExtensionPoints)
    (I : CentralizerModel D.extensionFrobenius δ) {R R' : CommAlgCat (CommRingCat.of F)}
    (f : R ⟶ R') (z : I.group.affinePoints R) :
    twistedChartModelUnits h D δ I R' (I.group.affinePointMap f z) =
      Units.map (Algebra.TensorProduct.map f.hom
        (AlgHom.id F (twistedChartCentralizerAlgebra D h δ))).toMonoidHom
        (twistedChartModelUnits h D δ I R z) :=
  modelChartUnits_natural c h D.extensionFrobenius (chartFrobenius D) (chartFrobenius_toAlgHom D)
    δ I f z

end Frobenius

end Langlands.Shimura.KottwitzLocal
