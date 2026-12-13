import Langlands.Algebra.FullWittCovectorDescent
import Langlands.Geometry.FormalGroup.DieudonneCovectorAffineEvaluation

/-! # Left exactness of primitive covector pullback -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism

variable {k : Type u} [Field k]
variable {G H J : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]

local notation "A[" G "]" => hopfAlgebra (CommGroupScheme.toGrp G)

private abbrev coordinateHom (f : G ⟶ H) : A[H] →ₐc[k] A[G] := (pullback f.toMul).hom

local notation "φ[" f "]" => coordinateHom f

omit [IsAffine G.X.left] in
private theorem affineLocalLift {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) :
    ∃ (T : CommAlgCat.{u} (CommRingCat.of k)) (s : A[J] →ₐ[k] T) (ℓ : A[H] →ₐ[k] T),
      s.toRingHom.FaithfullyFlat ∧ ℓ.comp φ[q].toAlgHom = s := by
  let C := CommAlgCat.of (CommRingCat.of k) A[J]
  obtain ⟨T, s, hs, _, x, hx⟩ :=
    h.2.2 C (affinePointEquiv J C (toConv (AlgHom.id k A[J])))
  obtain ⟨a, rfl⟩ := (affinePointEquiv H T).surjective x
  refine ⟨T, s.hom, a.ofConv, hs, ?_⟩
  apply toConv_injective
  apply (affinePointEquiv J T).injective
  rw [affinePointEquiv_comp_hom]
  have he := affinePointEquiv_comp_coeff (G := J) s (AlgHom.id k A[J])
  rw [AlgHom.comp_id] at he
  exact hx.trans he.symm

omit [IsAffine G.X.left] in
private theorem coordinatePullback_injective {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) :
    Function.Injective φ[q] := by
  obtain ⟨T, s, ℓ, hs, he⟩ := affineLocalLift h
  intro a b hab
  apply hs.injective
  rw [← he]
  exact congrArg ℓ hab

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

attribute [local instance] coordinateCharP

omit [IsAffine G.X.left] in
/-- Pullback along the affine fppf quotient is injective on the primitive
covectors. -/
theorem pullbackCovector_injective_of_fppf {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) :
    Function.Injective (pullbackCovector p k q) :=
  map_injective p k φ[q] (coordinatePullback_injective h)

private theorem same_eval_of_same_quotient {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) (y : ofGroupScheme p k H)
    (hy : pullbackCovector p k i y = 0)
    {T : Type u} [CommRing T] [Algebra k T] [CharP T p]
    {a b : A[H] →ₐ[k] T} (hab : a.comp φ[q].toAlgHom = b.comp φ[q].toAlgHom) :
    WittCovector.Full.map a y.val = WittCovector.Full.map b y.val := by
  let S := CommAlgCat.of (CommRingCat.of k) T
  let eH := affinePointEquiv H S
  let Q := (yonedaGrp.map q.toMul).app (op (CommGroupScheme.affineTest S))
  have hQ : Q (eH (toConv a)) = Q (eH (toConv b)) := by
    change eH (toConv a) ≫ q.toMul.hom.hom = eH (toConv b) ≫ q.toMul.hom.hom
    rw [← affinePointEquiv_comp_hom, ← affinePointEquiv_comp_hom, hab]
  have hker : eH (toConv a * (toConv b)⁻¹) ≫ q.toMul.hom.hom = 1 := by
    change Q (eH (toConv a * (toConv b)⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, hQ, mul_inv_cancel]
  obtain ⟨z, hz⟩ := (h.2.1 S _).mp hker
  obtain ⟨c, rfl⟩ := (affinePointEquiv G S).surjective z
  have hd : toConv (c.ofConv.comp φ[i].toAlgHom) = toConv a * (toConv b)⁻¹ := by
    apply eH.injective
    rw [affinePointEquiv_comp_hom]
    exact hz
  have he : evaluate (B := T) y (toConv a * (toConv b)⁻¹) = 1 := by
    rw [← hd]
    change WittCovector.Full.map (c.ofConv.comp φ[i].toAlgHom) y.val = 0
    rw [WittCovector.Full.map_comp, LinearMap.comp_apply]
    have hval : WittCovector.Full.map φ[i].toAlgHom y.val = 0 := congrArg Subtype.val hy
    rw [hval, map_zero]
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact congrArg Multiplicative.toAdd he

private theorem mem_primitives_of_map {A B : Type u} [CommRing A] [CommRing B]
    [Bialgebra k A] [Bialgebra k B] [CharP A p] [CharP B p]
    (f : A →ₐc[k] B) (hf : Function.Injective f) {z : WittCovector.Full p A}
    (hz : WittCovector.Full.map f.toAlgHom z ∈ primitives p k B) :
    z ∈ primitives p k A := by
  let _ : CharP (A ⊗[k] A) p := bialgebraCharP p k _
  let _ : CharP (B ⊗[k] B) p := bialgebraCharP p k _
  let t := Algebra.TensorProduct.map f.toAlgHom f.toAlgHom
  have ht : Function.Injective t :=
    TensorProduct.map_injective_of_flat_flat f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap hf hf
  apply (mem_primitives_iff p k A).mpr
  apply WittCovector.Full.map_injective t ht
  simp only [map_add, ← LinearMap.comp_apply, ← WittCovector.Full.map_comp]
  change WittCovector.Full.map (t.comp (Bialgebra.comulAlgHom k A)) z =
    WittCovector.Full.map (t.comp Algebra.TensorProduct.includeLeft) z +
      WittCovector.Full.map (t.comp Algebra.TensorProduct.includeRight) z
  unfold t
  rw [BialgHom.map_comp_comulAlgHom f, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  simpa only [WittCovector.Full.map_comp, LinearMap.comp_apply] using
    (mem_primitives_iff p k B).mp hz

set_option maxRecDepth 4000 in
private theorem pullbackCovector_comp_eq_zero {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) (x : ofGroupScheme p k J) :
    pullbackCovector p k i (pullbackCovector p k q x) = 0 := by
  let T := CommAlgCat.of (CommRingCat.of k) A[G]
  let xG := affinePointEquiv G T (toConv (AlgHom.id k A[G]))
  have hx : (xG ≫ i.toMul.hom.hom) ≫ q.toMul.hom.hom = 1 :=
    (h.2.1 T _).mpr ⟨xG, rfl⟩
  have hc : toConv (φ[i].toAlgHom.comp φ[q].toAlgHom) =
      (1 : WithConv (A[J] →ₐ[k] A[G])) := by
    apply (affinePointEquiv J T).injective
    rw [map_one, affinePointEquiv_comp_hom]
    have he := affinePointEquiv_comp_hom (T := T) i (AlgHom.id k A[G])
    rw [AlgHom.id_comp] at he
    rw [he]
    exact hx
  have he := map_conv_one (B := A[G]) p k x
  rw [← hc, ofConv_toConv, WittCovector.Full.map_comp, LinearMap.comp_apply] at he
  apply Subtype.ext
  change (map p k φ[i] (map p k φ[q] x)).val = 0
  rw [map_val, map_val]
  exact he

/-- Primitive covectors are left exact on an affine fppf short exact
sequence. A covector vanishing on the kernel is descended from a lift of
the universal quotient point. -/
theorem pullbackCovector_exact_of_fppf {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) :
    Function.Exact (pullbackCovector p k q) (pullbackCovector p k i) := by
  intro y
  constructor
  · intro hy
    obtain ⟨T, s, ℓ, hs, hℓ⟩ := affineLocalLift h
    have hsInj := hs.injective
    let : Nontrivial A[J] := (Bialgebra.counitAlgHom k _).toRingHom.domain_nontrivial
    let : Nontrivial A[H] := (Bialgebra.counitAlgHom k _).toRingHom.domain_nontrivial
    let : Nontrivial T := hsInj.nontrivial
    let : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
    let : Algebra A[J] T := s.toRingHom.toAlgebra
    let : IsScalarTower k A[J] T := IsScalarTower.of_algHom s
    let : Module.FaithfullyFlat A[J] T := RingHom.faithfullyFlat_algebraMap_iff.mp hs
    let dl := (Algebra.TensorProduct.includeLeft : T →ₐ[A[J]] T ⊗[A[J]] T).restrictScalars k
    let dr := (Algebra.TensorProduct.includeRight : T →ₐ[A[J]] T ⊗[A[J]] T).restrictScalars k
    let : Nontrivial (T ⊗[A[J]] T) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left A[J] T).mpr inferInstance
    let : CharP (T ⊗[A[J]] T) p :=
      charP_of_injective_algebraMap (algebraMap k (T ⊗[A[J]] T)).injective p
    have hcomp : (dl.comp ℓ).comp φ[q].toAlgHom = (dr.comp ℓ).comp φ[q].toAlgHom := by
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hℓ]
      apply AlgHom.ext
      intro a
      exact DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := A[J]) (A := T) (B := T)) a
    have hdesc : WittCovector.Full.map dl (WittCovector.Full.map ℓ y.val) =
        WittCovector.Full.map dr (WittCovector.Full.map ℓ y.val) := by
      simp only [← LinearMap.comp_apply, ← WittCovector.Full.map_comp]
      exact same_eval_of_same_quotient h y hy hcomp
    obtain ⟨z, hz⟩ :=
      (WittCovector.Full.mem_range_map_iff_overlap k (A := A[J]) (B := T) _).mpr hdesc
    change WittCovector.Full.map s z = WittCovector.Full.map ℓ y.val at hz
    let : Algebra A[J] A[H] := φ[q].toAlgHom.toRingHom.toAlgebra
    let : IsScalarTower k A[J] A[H] := IsScalarTower.of_algHom φ[q].toAlgHom
    let L := (Algebra.TensorProduct.includeLeft : A[H] →ₐ[A[J]] A[H] ⊗[A[J]] T).restrictScalars k
    let R := (Algebra.TensorProduct.includeRight : T →ₐ[A[J]] A[H] ⊗[A[J]] T).restrictScalars k
    have hL : Function.Injective L :=
      FaithfulSMul.algebraMap_injective A[H] (A[H] ⊗[A[J]] T)
    let : Nontrivial (A[H] ⊗[A[J]] T) := hL.nontrivial
    let : CharP (A[H] ⊗[A[J]] T) p :=
      charP_of_injective_algebraMap (algebraMap k (A[H] ⊗[A[J]] T)).injective p
    have hLR : L.comp φ[q].toAlgHom = R.comp s := by
      apply AlgHom.ext
      intro a
      exact DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := A[J]) (A := A[H]) (B := T)) a
    have hsame : WittCovector.Full.map L y.val =
        WittCovector.Full.map (R.comp ℓ) y.val :=
      same_eval_of_same_quotient h y hy (by rw [AlgHom.comp_assoc, hℓ, hLR])
    have hzy : WittCovector.Full.map φ[q].toAlgHom z = y.val := by
      apply WittCovector.Full.map_injective L hL
      rw [← LinearMap.comp_apply, ← WittCovector.Full.map_comp, hLR, hsame,
        WittCovector.Full.map_comp, WittCovector.Full.map_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hz]
    have hprim : z ∈ primitives p k A[J] := by
      apply mem_primitives_of_map φ[q] (coordinatePullback_injective h)
      rw [hzy]
      exact y.property
    exact ⟨⟨z, hprim⟩, Subtype.ext hzy⟩
  · rintro ⟨x, rfl⟩
    exact pullbackCovector_comp_eq_zero h x

/-- The module of the quotient is identified by pullback with the kernel
of restriction to the subgroup. -/
def fppfKernelEquiv {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) :
    ofGroupScheme p k J ≃ₗ[WittVector p k] LinearMap.ker (pullbackCovector p k i) :=
  LinearEquiv.ofBijective
    ((pullbackCovector p k q).codRestrict _ (pullbackCovector_comp_eq_zero h)) (by
      constructor
      · intro x y he
        exact pullbackCovector_injective_of_fppf h (congrArg Subtype.val he)
      · intro y
        obtain ⟨x, hx⟩ := (pullbackCovector_exact_of_fppf h y.val).mp y.property
        exact ⟨x, Subtype.ext hx⟩)

@[simp]
theorem fppfKernelEquiv_apply_val {i : G ⟶ H} {q : H ⟶ J}
    (h : CommGroupScheme.AffineFppfShortExact i q) (x : ofGroupScheme p k J) :
    (fppfKernelEquiv h x).val = pullbackCovector p k q x := rfl

end Langlands.DieudonneCovectors
