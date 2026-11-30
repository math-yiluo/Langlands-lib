import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.GroupScheme.AffineCorepresented

/-! # Descent of Lie lattices through points over a square of coefficient rings -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace AffinePointDescent

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffine G.X.left]

/-- The spectrum of the coordinate algebra is the underlying scheme of `G`. -/
def coordIso : (algSpec R).obj (op (AffineCoordinates.algebra G)) ≅ G.X :=
  (Grp.forget _).mapIso (AffineCoordinates.groupSchemeIso G)

variable {G}
variable {S S' : Type u} [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- The coordinate algebra map of a point of `G` over an `R`-algebra. -/
def coord (x : Lie.AffinePoints G S) :
    AffineCoordinates.algebra G ⟶ CommAlgCat.of R S :=
  (algSpec.fullyFaithful.preimage (x ≫ (coordIso G).inv)).unop

theorem map_coord (x : Lie.AffinePoints G S) :
    (algSpec R).map (coord x).op ≫ (coordIso G).hom = x := by
  rw [coord, Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem coord_injective : Function.Injective (coord (G := G) (S := S)) := by
  intro x y h
  rw [← map_coord x, ← map_coord y, h]

theorem coord_affineMap (f : S →ₐ[R] S') (x : Lie.AffinePoints G S) :
    coord (Lie.affineMap G f x) = coord x ≫ CommAlgCat.ofHom f := by
  apply Quiver.Hom.op_inj
  apply algSpec.fullyFaithful.map_injective
  rw [← cancel_mono (coordIso G).hom, map_coord, Lie.affineMap_apply, op_comp,
    Functor.map_comp, Category.assoc, map_coord]

/-- Extension of coefficients along an injective algebra map is injective on points. -/
theorem affineMap_injective (f : S →ₐ[R] S') (hf : Function.Injective f) :
    Function.Injective (Lie.affineMap G f) := by
  intro x y h
  apply coord_injective
  have h' := congrArg coord h
  rw [coord_affineMap, coord_affineMap] at h'
  ext c
  exact hf (congrArg (fun φ => φ.hom c) h')

/-- A point whose coordinates lie in the image of an injective algebra map comes from a point
over the source. -/
theorem exists_affineMap_eq (f : S →ₐ[R] S') (hf : Function.Injective f)
    (x : Lie.AffinePoints G S') (hx : ∀ c, (coord x).hom c ∈ f.range) :
    ∃ y : Lie.AffinePoints G S, Lie.affineMap G f y = x := by
  let e := AlgEquiv.ofInjective f hf
  let φ : AffineCoordinates.algebra G →ₐ[R] S :=
    (e.symm : f.range →ₐ[R] S).comp ((coord x).hom.codRestrict f.range hx)
  refine ⟨(algSpec R).map (CommAlgCat.ofHom φ).op ≫ (coordIso G).hom, ?_⟩
  apply coord_injective
  rw [coord_affineMap]
  have : coord ((algSpec R).map (CommAlgCat.ofHom φ).op ≫ (coordIso G).hom) =
      CommAlgCat.ofHom φ := by
    apply Quiver.Hom.op_inj
    apply algSpec.fullyFaithful.map_injective
    rw [← cancel_mono (coordIso G).hom, map_coord]
  rw [this]
  ext c
  change f (e.symm _) = _
  rw [← AlgEquiv.ofInjective_apply f hf, AlgEquiv.apply_symm_apply]
  rfl

/-- **Descent of points across a square of coefficient algebras.** Let `f : S → T` be injective,
and `g : T → T'`, `f' : S' → T'` be such that an element of `T` whose image under `g` lies in the
image of `f'` lies in the image of `f`. A point over `T` whose extension to `T'` comes from `S'`
comes from `S`. -/
theorem exists_affineMap_eq_of_square {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T']
    [Algebra R T'] (f : S →ₐ[R] T) (hf : Function.Injective f) (g : T →ₐ[R] T')
    (f' : S' →ₐ[R] T') (hsq : ∀ c : T, g c ∈ f'.range → c ∈ f.range)
    (x : Lie.AffinePoints G T) (z : Lie.AffinePoints G S')
    (hxz : Lie.affineMap G g x = Lie.affineMap G f' z) :
    ∃ y : Lie.AffinePoints G S, Lie.affineMap G f y = x := by
  refine exists_affineMap_eq f hf x fun c => hsq _ ?_
  have h := congrArg (fun p => (coord p).hom c) hxz
  simp only [coord_affineMap] at h
  exact ⟨(coord z).hom c, h.symm⟩

end AffinePointDescent

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- The point of the model over `K[ε]` underlying the generic image of an integral tangent
point is the coefficient extension of that tangent point. -/
theorem affineBaseChangeEquiv_lieMap (W : M.LieModule) :
    Lie.affineBaseChangeEquiv R K M.group (DualNumber K)
        ((M.lieMap W).toMul.val ≫ M.genericIso.inv.hom.hom) =
      Lie.affineMap M.group (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K))
        W.toMul.val := by
  have hi : M.genericIso.hom.hom.hom ≫ M.genericIso.inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) M.genericIso.hom_inv_id
  have hval : (M.lieMap W).toMul.val =
      ((Lie.kernelBaseChangeLinearEquiv R K M.group K).symm
        (lieKernelMapLinear M.group (Algebra.ofId R K) W)).toMul.val ≫
          M.genericIso.hom.hom.hom := rfl
  rw [hval, Category.assoc, hi, Category.comp_id]
  change (Lie.kernelBaseChangeLinearEquiv R K M.group K
    ((Lie.kernelBaseChangeLinearEquiv R K M.group K).symm _)).toMul.val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- A generic tangent vector lies in the Lie lattice of `M` as soon as the corresponding point of
the model over `K[ε]` comes from a point over `R[ε]`. -/
theorem mem_lieLattice_of_affineBaseChangeEquiv_eq (X : GenericLie R G)
    (w : Lie.AffinePoints M.group (DualNumber R))
    (h : Lie.affineBaseChangeEquiv R K M.group (DualNumber K)
        ((Additive.toMul X).val ≫ M.genericIso.inv.hom.hom) =
      Lie.affineMap M.group (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K)) w) :
    X ∈ M.lieLattice := by
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have hw : Lie.reduction M.group w = 1 := by
    apply AffinePointDescent.affineMap_injective (Algebra.ofId R K) (IsFractionRing.injective R K)
    rw [map_one]
    have h1 : Lie.affineMap M.group (Algebra.ofId R K) (Lie.reduction M.group w) =
        Lie.affineMap M.group ((TrivSqZeroExt.fstHom K K K).restrictScalars R)
          (Lie.affineMap M.group
            (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId R K)) w) := by
      rw [Lie.reduction, ← Lie.affineMap_comp, ← Lie.affineMap_comp]
      rfl
    rw [h1, ← h, ← Lie.affineBaseChangeEquiv_naturality]
    have h2 : Lie.affineMap M.genericFibre (TrivSqZeroExt.fstHom K K K)
        ((Additive.toMul X).val ≫ M.genericIso.inv.hom.hom) = 1 := by
      rw [Lie.affineMap_apply, ← Category.assoc]
      change Lie.reduction G (Additive.toMul X).val ≫ M.genericIso.inv.hom.hom = 1
      rw [(Additive.toMul X).property, MonObj.one_comp]
    rw [h2, map_one]
  refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  apply M.affinePoints_ext (C := DualNumber K)
  rw [affineBaseChangeEquiv_lieMap, h]
  rfl

variable (A L : Type u) [CommRing A] [IsDomain A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

/-- **Descent of the Lie lattice.** If the integral ring `A` of `L` meets `K` exactly in `R`, a
tangent vector of `G` lies in the Lie lattice of `M` as soon as its base change lies in the Lie
lattice of the base-changed model `M.baseChange A L`. -/
theorem mem_lieLattice_of_baseChangeMap_mem_of_range_iff
    (hintersection : ∀ x : K,
      algebraMap K L x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap R K))
    (X : GenericLie R G)
    (hX : GenericLie.baseChangeMap R A L G X ∈ (M.baseChange A L).lieLattice) :
    X ∈ M.lieLattice := by
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  obtain ⟨Z, hZ⟩ := hX
  -- the point of the base-changed model attached to `Z`
  have e1 : Lie.affineBaseChangeEquiv A L
      ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group) (DualNumber L)
      ((Additive.toMul ((M.baseChange A L).lieMap Z)).val ≫
        (M.baseChange A L).genericIso.inv.hom.hom) =
      Lie.affineMap ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group)
        (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId A L)) (Additive.toMul Z).val :=
    (M.baseChange A L).affineBaseChangeEquiv_lieMap Z
  have e2 := M.affineBaseChangeEquiv_baseChangeGenericIso A L (B := DualNumber L)
    ((Additive.toMul ((M.baseChange A L).lieMap Z)).val ≫
      (M.baseChange A L).genericIso.inv.hom.hom)
  have hii : (M.baseChange A L).genericIso.inv.hom.hom ≫
      (M.baseChange A L).genericIso.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) (M.baseChange A L).genericIso.inv_hom_id
  rw [Category.assoc, hii, Category.comp_id, e1, Lie.affineBaseChangeEquiv_naturality] at e2
  -- the point attached to the base change of `X`
  have hY : Lie.affineBaseChangeEquiv K L G (DualNumber L)
      (Additive.toMul ((M.baseChange A L).lieMap Z)).val =
      Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId K L))
        (Additive.toMul X).val := by
    rw [hZ, GenericLie.baseChangeMap_apply]
    change (Lie.kernelBaseChangeEquiv K L G L ((Lie.kernelBaseChangeEquiv K L G L).symm _)).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hii' : M.genericIso.hom.hom.hom ≫ M.genericIso.inv.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) M.genericIso.hom_inv_id
  have hG : Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K)
        (Algebra.ofId K L)) (Additive.toMul X).val ≫ M.genericIso.inv.hom.hom =
      Lie.affineMap M.genericFibre
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) (Algebra.ofId K L))
        ((Additive.toMul X).val ≫ M.genericIso.inv.hom.hom) := by
    rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  rw [hY, hG, Lie.affineBaseChangeEquiv_naturality] at e2
  -- descend coordinatewise
  have hsq : ∀ c : DualNumber K,
      (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of K) (Algebra.ofId K L)).restrictScalars R c ∈
          ((GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of A) (Algebra.ofId A L)).restrictScalars R).range →
        c ∈ (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R K)).range := by
    rintro c ⟨d, hd⟩
    have h1 : algebraMap K L c.fst ∈ Set.range (algebraMap A L) :=
      ⟨d.fst, congrArg TrivSqZeroExt.fst hd⟩
    have h2 : algebraMap K L c.snd ∈ Set.range (algebraMap A L) :=
      ⟨d.snd, congrArg TrivSqZeroExt.snd hd⟩
    obtain ⟨e₁, he₁⟩ := (hintersection _).1 h1
    obtain ⟨e₂, he₂⟩ := (hintersection _).1 h2
    exact ⟨(e₁, e₂), TrivSqZeroExt.ext he₁ he₂⟩
  obtain ⟨w, hw⟩ := AffinePointDescent.exists_affineMap_eq_of_square
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R K))
    (fun a b hab => TrivSqZeroExt.ext (IsFractionRing.injective R K (congrArg TrivSqZeroExt.fst hab))
      (IsFractionRing.injective R K (congrArg TrivSqZeroExt.snd hab)))
    _ _ hsq _ _ e2
  exact M.mem_lieLattice_of_affineBaseChangeEquiv_eq X w hw.symm

end IntegralModel

end Langlands.GroupScheme
