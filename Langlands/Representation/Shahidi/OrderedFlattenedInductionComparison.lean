import Langlands.Representation.Shahidi.JacquetOrderedFactorMaps
import Langlands.Representation.NormalizedIntertwining.RefinementStagesEvaluation

/-!
# Comparison of ordered and consecutive induction in stages

The ordered equivalence computes with a numbering of the nested labels and
transports each inducing carrier. The consecutive equivalence uses the
flattened shape's numbering and regroups the coefficient tensor directly.
Their evaluations agree under the canonical identifications of the data.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Parabolic

open GeneralLinear Geometric FiniteTensor

universe uF uV uW uX uY uZ

private theorem tensorEval_comp {ι : Type} [Fintype ι]
    {X : ι → Type uW} {Y : ι → Type uX} {Z : ι → Type uY} {W : ι → Type uZ}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (L : ∀ i, Z i ≃ₗ[ℂ] W i) (ev' : ∀ i, Y i →ₗ[ℂ] Z i)
    (G : ∀ i, X i →ₗ[ℂ] Y i) (ev : ∀ i, X i →ₗ[ℂ] W i)
    (h : ∀ i x, L i (ev' i (G i x)) = ev i x) :
    (PiTensorProduct.congr L).toLinearMap.comp
      ((PiTensorProduct.map ev').comp (PiTensorProduct.map G)) = PiTensorProduct.map ev := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change PiTensorProduct.congr L
    (PiTensorProduct.map ev' (PiTensorProduct.map G (PiTensorProduct.tprod ℂ x))) =
    PiTensorProduct.map ev (PiTensorProduct.tprod ℂ x)
  simp only [PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => h i (x i))

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} (D : BlockShape N) (S : BlockRefinement D)
  (C : letI := T.topology; ∀ i j,
    SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier))

local notation "B" => D.flatten S
local notation "e" => D.flattenBlockEquiv S
local notation "hs" => (fun q => Eq.symm (D.flatten_size_flattenBlockEquiv S q))
local notation "σ" => flattenedSmoothFamily F T D S C
local notation "innerFamily" => orderedRefinementInnerFamily F T S e hs σ

private theorem transportedSmoothRep_heq {r s : ℕ}
    (h : r = s) (V : letI := T.topology;
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) :
    HEq (h ▸ V : letI := T.topology;
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear s F.Carrier)) V := by
  cases h
  rfl

private theorem innerFamily_eq (i : Fin D.length) :
    innerFamily i = C i := by
  let := T.topology
  funext j
  let q : Σ i : Fin D.length, Fin (S i).length := ⟨i, j⟩
  have hdep (x y : Σ i : Fin D.length, Fin (S i).length) (h : x = y) :
      HEq (C x.1 x.2) (C y.1 y.2) := by
    cases h
    rfl
  have hq := hdep _ q ((e).symm_apply_apply q)
  exact eq_of_heq ((transportedSmoothRep_heq F T ((hs) q).symm (σ (e q))).trans hq)

section FamilyTransport

variable {r : ℕ} (Q : BlockShape r)
  {ρ τ : letI := T.topology; ∀ j,
    SmoothRep.{0, uF, uV} ℂ (GeneralLinear (Q.size j) F.Carrier)}

private def familyTensorEquiv (h : ρ = τ) :
    letI := T.topology
    PiTensorProduct ℂ (fun j => (ρ j : Type uV)) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun j => (τ j : Type uV)) := by
  cases h
  exact LinearEquiv.refl ℂ _

private def factorCarrierEquiv {d : ℕ}
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier)}
    (h : X = Y) :
    letI := T.topology
    (X : Type uV) ≃ₗ[ℂ] (Y : Type uV) := by
  cases h
  exact LinearEquiv.refl ℂ _

private theorem factorCarrierEquiv_apply_heq {d : ℕ}
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier)}
    (h : X = Y) (x : letI := T.topology; (X : Type uV)) :
    HEq (factorCarrierEquiv F T h x) x := by
  cases h
  rfl

private theorem familyTensorEquiv_tprod (h : ρ = τ)
    (v : letI := T.topology; ∀ j, (ρ j : Type uV)) :
    familyTensorEquiv F T Q h (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun j => factorCarrierEquiv F T (congrFun h j) (v j)) := by
  cases h
  rfl

private abbrev productEval
    (δ : letI := T.topology; ∀ j,
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear (Q.size j) F.Carrier))
    (g : GeneralLinear r F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup r
  Induction.FiniteProductTensorBijective.evalLinear (Q.parabolic F.Carrier)
    (twist (T.parabolicHalfModulus Q)
      ((Q.blockTensor (fun j => (δ j).representation)).comp (Q.leviProjection F.Carrier))) g

private theorem productEval_familyEq (h : ρ = τ)
    (g : GeneralLinear r F.Carrier) : letI := T.topology
    ∀ f : (T.normalizedProductInductionFunctor Q).obj ρ,
      familyTensorEquiv F T Q h (productEval F T Q ρ g f) =
        productEval F T Q τ g (T.normalizedProductInductionFamilyEqEquiv Q h f) := by
  cases h
  intro f
  rfl

end FamilyTransport

private theorem rankCastLinearEquiv_apply_heq {r s : ℕ} (h : r = s)
    (V : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear s F.Carrier))
    (v : letI := T.topology; (V : Type uV)) :
    HEq (rankCastLinearEquiv F T h V v) v := by
  cases h
  rfl

set_option maxHeartbeats 850000 in
private theorem flattenCoefficientTensor_eq_ordered (z : letI := T.topology;
    PiTensorProduct ℂ (fun j => (σ j : Type uV))) :
    PiTensorProduct.congr (fun i => familyTensorEquiv F T (S i) (innerFamily_eq F T D S C i))
        (glRefinementLinearEquiv F T B D S e hs σ z) =
      (flattenCoefficientTensor D S (fun i j => (C i j : Type uV))).symm z := by
  let := T.topology
  let L := PiTensorProduct.congr
    (fun i => familyTensorEquiv F T (S i) (innerFamily_eq F T D S C i))
  let R := glRefinementLinearEquiv F T B D S e hs σ
  let K := flattenCoefficientTensor D S (fun i j => (C i j : Type uV))
  suffices hh : L.toLinearMap.comp R.toLinearMap = K.symm.toLinearMap by
    exact LinearMap.congr_fun hh z
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change L (R (PiTensorProduct.tprod ℂ v)) = K.symm (PiTensorProduct.tprod ℂ v)
  apply K.injective
  rw [K.apply_symm_apply]
  let w (i : Fin D.length) (j : Fin (S i).length) : (C i j : Type uV) :=
    factorCarrierEquiv F T (congrFun (innerFamily_eq F T D S C i) j)
      (rankCastLinearEquiv F T ((hs) ⟨i,j⟩) (σ (e ⟨i,j⟩)) (v (e ⟨i,j⟩)))
  have hL : L (R (PiTensorProduct.tprod ℂ v)) =
      PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (w i)) := by
    dsimp only [R, L]
    rw [glRefinementLinearEquiv_tprod, PiTensorProduct.congr_tprod]
    congr 1
    funext i
    exact familyTensorEquiv_tprod F T (S i) (innerFamily_eq F T D S C i) _
  rw [hL, show K (PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (w i))) =
    PiTensorProduct.tprod ℂ (fun k => w ((e).symm k).1 ((e).symm k).2) from
      flattenCoefficientTensor_tprod D S (fun i j => (C i j : Type uV)) w]
  congr 1
  funext k
  let q := (e).symm k
  have hv : HEq (v (e q)) (v k) := ((e).apply_symm_apply k) ▸ HEq.rfl
  exact eq_of_heq ((factorCarrierEquiv_apply_heq F T _ _).trans
    ((rankCastLinearEquiv_apply_heq F T _ _ _).trans hv))

local notation "hc" => (fun i j x => D.index_index_eq_flatten S (Sigma.mk i j) x)
local notation "ρ" => (fun i =>
  T.normalizedProductInduced (S i) (fun j => SmoothRep.representation (C i j)))

/-- Recover the \(i\)-th inner induction from the consecutively flattened
family using the inverse of the flattening labels. -/
def flattenedInnerInductionEquiv (i : Fin D.length) :
    letI := T.topology
    Representation.Equiv
      ((T.normalizedProductInductionFunctor (S i)).obj (innerFamily i)).representation
      (ρ i) :=
  letI := T.topology
  T.normalizedProductInductionFamilyEqEquiv (S i) (innerFamily_eq F T D S C i)

local notation "E" => flattenedInnerInductionEquiv F T D S C

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4500000 in
private theorem ordered_flatten_eval (g : GeneralLinear N F.Carrier)
    : letI := T.topology
    ∀ f : Induction.SmoothFunctions (D.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus D) ((D.blockTensor ρ).comp (D.leviProjection F.Carrier))),
    productEval F T B σ g
      (orderedNestedToFlatWithFactors F T S e hs σ hc ρ E f) =
      productEval F T B σ g (flattenProductInduction T D S C f) := by
  let := T.topology
  intro f
  let R := glRefinementLinearEquiv F T B D S e hs σ
  let K : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (fun j => (C i j : Type uV))) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun j => (σ j : Type uV)) :=
    flattenCoefficientTensor D S (fun i j => (C i j : Type uV))
  let L := PiTensorProduct.congr
    (fun i => familyTensorEquiv F T (S i) (innerFamily_eq F T D S C i))
  let G := orderedActualFactorEquiv F T S e hs σ ρ E
  let Φ := T.normalizedProductInducedEquiv D G
  let := T.generalLinearTopologicalGroup N
  let v := Induction.eval (D.parabolic F.Carrier) _ f g
  let evalFlat (g₀ : GeneralLinear N F.Carrier) := productEval F T B σ g₀
    (orderedNestedToFlatWithFactors F T S e hs σ hc ρ E f)
  let z := evalFlat g
  have hordered := orderedNestedToFlat_eval F T B D S e hs σ hc 1 g (Φ f)
  let point := D.leviEmbedding F.Carrier 1 * g
  have hpoint : point = g :=
    (congrArg (· * g) (D.leviEmbedding F.Carrier).map_one).trans (one_mul g)
  have hmod : (T.leviHalfModulus D 1 : ℂ) = 1 :=
    congrArg (fun u : ℂˣ => (u : ℂ)) (T.leviHalfModulus D).map_one
  let ev (i : Fin D.length) := productEval F T (S i) (C i) 1
  let ev' (i : Fin D.length) : _ →ₗ[ℂ]
      PiTensorProduct ℂ (fun j => (innerFamily i j : Type uV)) :=
    orderedRefinementInnerEval F T B D S e hs σ 1 i
  let toInner (i : Fin D.length) := (G i).toLinearMap
  let out := R.symm (PiTensorProduct.map ev' (PiTensorProduct.map toInner v))
  have ho : evalFlat point = (T.leviHalfModulus D 1 : ℂ) • out := hordered
  have hz : z = out :=
    (congrArg evalFlat hpoint.symm).trans
      (ho.trans ((congrArg (· • out) hmod).trans (one_smul ℂ out)))
  have hf0 := flattenProductInduction_eval T D S C f g
  with_unfolding_all change _ = flattenInnerEvaluation T D S C 1 v at hf0
  change productEval F T B σ g (flattenProductInduction T D S C f) = _ at hf0
  have hfinner : flattenInnerEvaluation T D S C 1 v = K (PiTensorProduct.map ev v) := by
    rfl
  have hf := hf0.trans hfinner
  have hR : R z = PiTensorProduct.map ev' (PiTensorProduct.map toInner v) :=
    (congrArg R hz).trans (R.apply_symm_apply _)
  have hcomm := tensorEval_comp
    (fun i => familyTensorEquiv F T (S i) (innerFamily_eq F T D S C i))
    ev' toInner ev (by
    intro i x
    change familyTensorEquiv F T (S i) (innerFamily_eq F T D S C i)
      (productEval F T (S i) (innerFamily i) 1 ((E i).symm x)) =
        productEval F T (S i) (C i) 1 x
    have h := productEval_familyEq F T (S i) (innerFamily_eq F T D S C i)
      1 ((E i).symm x)
    change _ = ev i (E i ((E i).symm x)) at h
    exact h.trans (congrArg (ev i) ((E i).apply_symm_apply x)))
  have hcoeff := flattenCoefficientTensor_eq_ordered F T D S C z
  with_unfolding_all change L (R z) = K.symm z at hcoeff
  have hv := LinearMap.congr_fun hcomm v
  with_reducible_and_instances
    change L (PiTensorProduct.map ev' (PiTensorProduct.map toInner v)) =
      PiTensorProduct.map ev v at hv
  have hK := hcoeff.symm.trans ((congrArg L hR).trans hv)
  have hzfinal : z = K (PiTensorProduct.map ev v) :=
    K.symm.injective (hK.trans (K.symm_apply_apply _).symm)
  exact hzfinal.trans hf.symm

set_option maxHeartbeats 1300000 in
/-- The two induction-in-stages equivalences agree for the consecutive flattened
family when the canonical identifications of the inner inductions are used. -/
theorem orderedNestedToFlatWithFactors_eq_flattenProductInduction :
    letI := T.topology
    orderedNestedToFlatWithFactors F T S e hs σ hc ρ E = flattenProductInduction T D S C := by
  let := T.topology
  apply Representation.Equiv.ext
  funext f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact ordered_flatten_eval F T D S C g f

set_option maxHeartbeats 1300000 in
/-- Transport the comparison using equal shapes, numberings, and inducing
families. The result is a heterogeneous equality of the section maps. -/
theorem orderedNestedToFlatWithFactors_heq_flattenProductInduction
    {Q : BlockShape N} (hQ : D.flatten S = Q)
    (label : ((i : Fin D.length) × Fin (S i).length) ≃ Fin Q.length)
    (hlabel : HEq (D.flattenBlockEquiv S) label)
    (hsize : ∀ a, (S a.1).size a.2 = Q.size (label a))
    (hindex : ∀ i j x, D.index i ((S i).index j x) =
      Q.index (label ⟨i, j⟩) (Fin.cast (hsize ⟨i, j⟩) x))
    (τ : letI := T.topology; ∀ k,
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear (Q.size k) F.Carrier))
    (hτ : HEq (flattenedSmoothFamily F T D S C) τ)
    (hinner : ∀ i, orderedRefinementInnerFamily F T S label hsize τ i = C i) :
    letI := T.topology
    HEq (orderedNestedToFlatWithFactors F T S label hsize τ hindex ρ
      (fun i => T.normalizedProductInductionFamilyEqEquiv (S i) (hinner i)))
      (flattenProductInduction T D S C) := by
  let := T.topology
  subst Q
  have hl := eq_of_heq hlabel
  subst label
  have ht := eq_of_heq hτ
  subst τ
  exact heq_of_eq (orderedNestedToFlatWithFactors_eq_flattenProductInduction F T D S C)

end Langlands.Parabolic
