import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.CocharacterTransportNaturality

/-!
# Galois conjugates of homomorphisms of base-changed groups and their differentials

For a morphism `b : S ⟶ B`, an endomorphism `a : S ⟶ S` over `B` and group schemes `G`, `H`
over `B`, the conjugate of a homomorphism `f : G_S ⟶ H_S` by `a` is its base change along `a`
followed by the canonical descent identifications `descentBaseChangeIso`. A homomorphism
satisfies the compatibility hypothesis of `Langlands.GroupScheme.Descent.GaloisHom.exists_hom`
for `a` exactly when it equals its conjugate. On points, the conjugate of `f` evaluates `f` on
the same point of `G` over `B` with its `S`-structure changed by `a`.

For a ring extension `K / k`, `σ ∈ Aut_k(K)` and group schemes `G`, `H` over `Spec k` whose
structure morphisms are affine, the differential of the conjugate of a homomorphism
`f : G_K ⟶ H_K` by `Spec σ` is the conjugate of the differential of `f` by the canonical
`σ`-semilinear maps `Lie.baseChangeGaloisEquiv` on the Lie algebras of `G_K` and `H_K`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

section Descent

variable {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)

/-- The conjugate of a homomorphism `f : G_S ⟶ H_S` by an endomorphism `a` of `S` over `B`:
the base change of `f` along `a`, composed with the canonical descent identifications. -/
def descentConjugate {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) :
    (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H :=
  (descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map f ≫
    (descentBaseChangeIso b a ha H).hom

/-- A homomorphism equals its conjugate exactly when it is compatible with the descent
identifications. -/
theorem descentConjugate_eq_iff {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) :
    descentConjugate b a ha f = f ↔
      (GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom =
        (descentBaseChangeIso b a ha G).hom ≫ f := by
  rw [descentConjugate, Iso.inv_comp_eq]

/-- Conjugation preserves identities. -/
@[simp] theorem descentConjugate_id (G : GroupScheme B) :
    descentConjugate b a ha (𝟙 ((GroupScheme.baseChange b).obj G)) = 𝟙 _ := by
  rw [descentConjugate, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- Conjugation preserves composition. -/
theorem descentConjugate_comp {G H C : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (g : (GroupScheme.baseChange b).obj H ⟶ (GroupScheme.baseChange b).obj C) :
    descentConjugate b a ha (f ≫ g) = descentConjugate b a ha f ≫ descentConjugate b a ha g := by
  simp only [descentConjugate, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The base change of a homomorphism defined over `B` is its own conjugate. -/
theorem descentConjugate_baseChange {G H : GroupScheme B} (f : G ⟶ H) :
    descentConjugate b a ha ((GroupScheme.baseChange b).map f) =
      (GroupScheme.baseChange b).map f := by
  rw [descentConjugate, descentBaseChangeIso_naturality, Iso.inv_hom_id_assoc]

/-- The descent identification, read on points over `B`: it sends a point `z` of the base change
along `a` to the point of `G_S` over the test scheme with its `S`-structure changed by `a`. -/
theorem descentPoint_comp_descentBaseChangeIso_hom (G : GroupScheme B) (T : Over S)
    (z : T ⟶ ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X) :
    descentPoint b a ha G T (z ≫ (descentBaseChangeIso b a ha G).hom.hom.hom) =
      baseChangePointsEquiv a ((GroupScheme.baseChange b).obj G) T z := by
  apply (baseChangePointsEquiv b G ((Over.map a).obj T)).injective
  rw [baseChangePointsEquiv_descentPoint, baseChangePointsEquiv_descent, Iso.inv_hom_id_assoc]

/-- The conjugate of `f` evaluates `f` on the same point of `G` with its `S`-structure changed
by `a`. -/
theorem descentPoint_comp_descentConjugate {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) (T : Over S)
    (y : T ⟶ ((GroupScheme.baseChange b).obj G).X) :
    descentPoint b a ha H T (y ≫ (descentConjugate b a ha f).hom.hom) =
      descentPoint b a ha G T y ≫ f.hom.hom := by
  have e1 : y ≫ (descentConjugate b a ha f).hom.hom =
      (y ≫ (descentBaseChangeIso b a ha G).inv.hom.hom ≫
        ((GroupScheme.baseChange a).map f).hom.hom) ≫
          (descentBaseChangeIso b a ha H).hom.hom.hom := by
    simp only [descentConjugate, Grp.comp_hom_hom, Category.assoc]
  have e2 : y = (y ≫ (descentBaseChangeIso b a ha G).inv.hom.hom) ≫
      (descentBaseChangeIso b a ha G).hom.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  rw [e1, descentPoint_comp_descentBaseChangeIso_hom, ← Category.assoc]
  refine (baseChangePointsEquiv_comp a f T _).trans ?_
  conv_rhs => rw [e2]
  rw [descentPoint_comp_descentBaseChangeIso_hom]

end Descent

section Galois

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K] (σ : K ≃ₐ[k] K)

/-- If a homomorphism `f'` evaluated on any point corresponds under descent along `Spec σ` to
`f` evaluated on the descended point, then the same holds for the twisted affine points.
The homomorphisms are parameters, so their construction is never unfolded. -/
theorem galoisTestPoint_comp_of_descentPoint {G H : GroupScheme (Spec (CommRingCat.of k))}
    (f f' : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K)))
      (y : U ⟶ ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X),
      descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) H U
          (y ≫ f'.hom.hom) =
        descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G U y ≫
          f.hom.hom)
    (A : Type u) [CommRing A] [Algebra K A]
    (x : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) A) :
    Lie.galoisTestPoint k K σ A H (x ≫ f'.hom.hom) =
      Lie.galoisTestPoint k K σ A G x ≫ f.hom.hom := by
  rw [Lie.galoisTestPoint, Lie.galoisTestPoint, hf, Category.assoc]

/-- Twisting a point to the twisted test algebra is injective. -/
theorem galoisTestPoint_injective (G : GroupScheme (Spec (CommRingCat.of k)))
    (A : Type u) [CommRing A] [Algebra K A] :
    Function.Injective (Lie.galoisTestPoint k K σ A G) := by
  intro x y h
  apply descentPoint_injective (algebraBaseMap k K) (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) G _
  exact (cancel_epi _).1 h

/-- The `K`-algebra map from `K[ε]` to the twisted algebra `K[ε]^σ` applying `σ` to both
coordinates. -/
def galoisDualNumberAlgHom :
    DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K) where
  toFun z := GeneralLinear.DualNumber.coefficientMap σ.toRingHom z
  map_one' := (GeneralLinear.DualNumber.coefficientMap σ.toRingHom).map_one
  map_mul' := (GeneralLinear.DualNumber.coefficientMap σ.toRingHom).map_mul
  map_zero' := (GeneralLinear.DualNumber.coefficientMap σ.toRingHom).map_zero
  map_add' := (GeneralLinear.DualNumber.coefficientMap σ.toRingHom).map_add
  commutes' c := by
    change GeneralLinear.DualNumber.coefficientMap σ.toRingHom (algebraMap K (DualNumber K) c) =
      algebraMap K (DualNumber K) (σ c)
    apply TrivSqZeroExt.ext
    · change σ ((algebraMap K (DualNumber K) c).fst) = (algebraMap K (DualNumber K) (σ c)).fst
      rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl]
    · change σ ((algebraMap K (DualNumber K) c).snd) = (algebraMap K (DualNumber K) (σ c)).snd
      rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inl, map_zero]

variable {k K}

local instance galoisConjugateBaseChangeAffine
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable (k K)

/-- The twisted point of the dual-number point of the Galois image of a Lie vector is the image
of the original dual-number point under `K[ε] → K[ε]^σ`. -/
theorem galoisTestPoint_baseChangeGaloisEquiv (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom]
    (x : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)) :
    Lie.galoisTestPoint k K σ (DualNumber K) G (Lie.baseChangeGaloisEquiv k K G σ x).toMul.val =
      Lie.affineMap ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)
        (galoisDualNumberAlgHom k K σ) x.toMul.val := by
  apply (Lie.affineBaseChangeEquiv k K G (Lie.GaloisTestAlgebra σ (DualNumber K))).injective
  rw [Lie.affineBaseChangeEquiv_galoisTestPoint, Lie.affineBaseChangeEquiv_naturality]
  have h := congrArg (fun z => z.toMul.val)
    (LinearEquiv.apply_symm_apply (Lie.kernelBaseChangeLinearEquiv k K G K)
      (lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K G K x)))
  change Lie.affineBaseChangeEquiv k K G (DualNumber K)
      ((Lie.kernelBaseChangeLinearEquiv k K G K).symm
        (lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K G K x))).toMul.val
      = _
  change (Lie.kernelBaseChangeLinearEquiv k K G K
      ((Lie.kernelBaseChangeLinearEquiv k K G K).symm
        (lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv k K G K x)))).toMul.val
      = _
  rw [h]
  rfl

/-- If `f'` corresponds to `f` under descent along `Spec σ` on all points, then the differential
of `f'` is the conjugate of the differential of `f` by the canonical `σ`-semilinear Galois maps. -/
theorem targetMapLinear_baseChangeGaloisEquiv_of_descentPoint
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f f' : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H)
    (hf : ∀ (U : Over (Spec (CommRingCat.of K)))
      (y : U ⟶ ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X),
      descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) H U
          (y ≫ f'.hom.hom) =
        descentPoint (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G U y ≫
          f.hom.hom)
    (x : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)) :
    Lie.targetMapLinear f' (CommRingCat.of K) (Lie.baseChangeGaloisEquiv k K G σ x) =
      Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear f (CommRingCat.of K) x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply galoisTestPoint_injective k K σ H (DualNumber K)
  change Lie.galoisTestPoint k K σ (DualNumber K) H
      ((Lie.baseChangeGaloisEquiv k K G σ x).toMul.val ≫ f'.hom.hom) = _
  rw [galoisTestPoint_comp_of_descentPoint k K σ f f' hf, galoisTestPoint_baseChangeGaloisEquiv,
    galoisTestPoint_baseChangeGaloisEquiv]
  simp only [Lie.affineMap_apply, Category.assoc]
  rfl

/-- The differential of the conjugate of `f` by `Spec σ` is the conjugate of the differential of
`f` by the canonical `σ`-semilinear Galois maps. -/
theorem targetMapLinear_descentConjugate_baseChangeGaloisEquiv
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H)
    (x : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)) :
    Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) f) (CommRingCat.of K) (Lie.baseChangeGaloisEquiv k K G σ x) =
      Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear f (CommRingCat.of K) x) :=
  targetMapLinear_baseChangeGaloisEquiv_of_descentPoint k K σ f _
    (descentPoint_comp_descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) f) x

/-- The inverse of the Galois map of `σ` is the Galois map of `σ⁻¹`. -/
theorem baseChangeGaloisEquiv_symm_apply (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom]
    (x : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)) :
    (Lie.baseChangeGaloisEquiv k K G σ).symm x = Lie.baseChangeGaloisEquiv k K G σ.symm x :=
  rfl

end Galois

end Langlands.GroupScheme
