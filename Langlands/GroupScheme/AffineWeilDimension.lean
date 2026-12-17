import Langlands.AlgebraicGeometry.FieldExtensionDimensionProof
import Langlands.AlgebraicGeometry.AffineSchemeScalarExtension
import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.Torus.Products
import Langlands.GroupScheme.ProductProperties

/-! # Dimension of Weil restriction of a finite type affine group over fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Langlands.AlgebraicGeometry.SchemeFiberGeometry
open P2MW.S_AlgebraicGeometry_exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one.P2mNormOpen
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffineWeil

private theorem dim_tensor (k A B : Type u) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  cases subsingleton_or_nontrivial B
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  · have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    obtain ⟨n, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg k B
    let f := Algebra.TensorProduct.map (AlgHom.id k A) g
    have hi' : Function.Injective f :=
      Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hi
    have hf' : f.toRingHom.Finite :=
      RingHom.Finite.tensorProductMap (f := AlgHom.id k A) (g := g) (RingHom.Finite.id A) hf
    rw [← ringKrullDim_eq_of_ringHom_isIntegral_of_injective f.toRingHom hf'.to_isIntegral hi',
      ← ringKrullDim_eq_of_ringHom_isIntegral_of_injective g.toRingHom hf.to_isIntegral hi,
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv k A).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

private theorem dim_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _

private theorem dim_affine (X : Scheme.{u}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) :=
  (dim_iso X.isoSpec).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

variable {k : Type u} [Field k]

private theorem dim_pullback {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (CommRingCat.of k)) (g : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    topologicalKrullDim (pullback f g : Scheme.{u}) =
      topologicalKrullDim X + topologicalKrullDim Y := by
  let _ : Algebra k Γ(X, ⊤) := (affineStructureMap f).hom.toAlgebra
  let _ : Algebra k Γ(Y, ⊤) := (affineStructureMap g).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, ⊤) := affineStructureMap_finiteType f
  have : Algebra.FiniteType k Γ(Y, ⊤) := affineStructureMap_finiteType g
  let e := asIso (pullback.map f g (Spec.map (affineStructureMap f))
    (Spec.map (affineStructureMap g)) X.isoSpec.hom Y.isoSpec.hom (𝟙 _)
    (by simp) (by simp))
  rw [dim_iso (e ≪≫ pullbackSpecIso k Γ(X, ⊤) Γ(Y, ⊤)), dim_affine X, dim_affine Y]
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans (dim_tensor k _ _)

theorem dim_baseChange (K : Type u) [Field K] [Algebra k K]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] :
    topologicalKrullDim ((baseChange (Spec.algebraMap k K)).obj H).X.left =
      topologicalKrullDim H.X.left := by
  let _ : Algebra k Γ(H.X.left, ⊤) := (affineStructureMap H.X.hom).hom.toAlgebra
  have : Algebra.FiniteType k Γ(H.X.left, ⊤) := affineStructureMap_finiteType H.X.hom
  change topologicalKrullDim (pullback H.X.hom (Spec.algebraMap k K) : Scheme.{u}) = _
  refine (dim_iso (affinePullbackTensorIso K H.X.hom)).trans ?_
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
  rw [ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm k Γ(H.X.left, ⊤) K).toRingEquiv,
    ← finiteTypeFieldExtensionRingDimensionInvariance k K Γ(H.X.left, ⊤), dim_affine H.X.left]

private theorem dim_groupIso {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H) :
    topologicalKrullDim G.X.left = topologicalKrullDim H.X.left :=
  dim_iso ((Over.forget _).mapIso ((Grp.forget _).mapIso e))

set_option backward.isDefEq.respectTransparency false

theorem dim_pi {I : Type u} [Finite I] (G : I → GroupScheme (Spec (CommRingCat.of k)))
    (ha : ∀ i, IsAffineHom (G i).X.hom) (ht : ∀ i, LocallyOfFiniteType (G i).X.hom)
    (r : ℕ) (hd : ∀ i, topologicalKrullDim (G i).X.left = (r : WithBot ℕ∞)) :
    topologicalKrullDim (pi G).X.left = ((Nat.card I * r : ℕ) : WithBot ℕ∞) := by
  refine Finite.induction_empty_option
    (P := fun J => ∀ (_ : Finite J) (F : J → GroupScheme (Spec (CommRingCat.of k))),
      (∀ j, IsAffineHom (F j).X.hom) → (∀ j, LocallyOfFiniteType (F j).X.hom) →
      (∀ j, topologicalKrullDim (F j).X.left = (r : WithBot ℕ∞)) →
      topologicalKrullDim (pi F).X.left = ((Nat.card J * r : ℕ) : WithBot ℕ∞))
    ?_ ?_ ?_ I inferInstance G ha ht hd
  · intro α β e ih _ F a t d
    have : Finite α := Finite.of_equiv β e.symm
    rw [← dim_groupIso (piEquivIso e F), ← Nat.card_congr e]
    exact ih this _ (fun i => a (e i)) (fun i => t (e i)) (fun i => d (e i))
  · intro _ F _ _ _
    rw [dim_groupIso (piEmptyIso F ≪≫ tensorUnitIso.symm)]
    change topologicalKrullDim (PrimeSpectrum k) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    simp
  · intro α _ ih _ F a t d
    let T := fun i => F (some i)
    have : IsAffineHom (pi T).X.hom := prop_pi_hom @IsAffineHom T fun i => a (some i)
    have : LocallyOfFiniteType (pi T).X.hom :=
      prop_pi_hom @LocallyOfFiniteType T fun i => t (some i)
    have : IsAffine (pi T).X.left := isAffine_of_isAffineHom (pi T).X.hom
    have : IsAffine (F none).X.left := isAffine_of_isAffineHom (F none).X.hom
    have he := ih inferInstance T (fun i => a (some i)) (fun i => t (some i))
      (fun i => d (some i))
    rw [dim_groupIso (piOptionIso F)]
    change topologicalKrullDim (pullback (F none).X.hom (pi T).X.hom : Scheme.{u}) = _
    let _ := Fintype.ofFinite α
    rw [dim_pullback, d none, he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_option, Nat.succ_mul, Nat.cast_add, add_comm]

/-- Dimension of a restriction of scalars from a finite separable extension. -/
theorem dim_groupScheme (k K : Type u) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [Algebra.IsSeparable k K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (r : ℕ)
    (hd : topologicalKrullDim H.X.left = (r : WithBot ℕ∞)) :
    topologicalKrullDim (groupScheme k K H).X.left =
      ((Module.finrank k K * r : ℕ) : WithBot ℕ∞) := by
  let Ω := AlgebraicClosure k
  have hs : ∀ x : K, ((minpoly k x).map (algebraMap k Ω)).Splits :=
    fun _ => IsAlgClosed.splits _
  refine (dim_baseChange Ω (groupScheme k K H)).symm.trans ?_
  refine (dim_groupIso (embeddingProductIso k K Ω hs H)).trans ?_
  rw [← AlgHom.natCard_of_splits k K Ω hs]
  apply dim_pi
  · intro τ
    exact isAffineHom_of_isAffine _
  · intro τ
    change LocallyOfFiniteType (pullback.snd H.X.hom (Spec.map (CommRingCat.ofHom τ.toRingHom)))
    infer_instance
  · intro τ
    let _ := τ.toRingHom.toAlgebra
    exact (dim_baseChange Ω H).trans hd

end Langlands.GroupScheme.AffineWeil
