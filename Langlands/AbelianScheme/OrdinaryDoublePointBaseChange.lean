import Langlands.AbelianScheme.NodeCompletionBaseChange
import Langlands.AlgebraicGeometry.AffineSchemeScalarExtension

/-! # Ordinary double points under extension of the base field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Langlands.RingTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme

section Transport

variable {k : Type u} [Field k] {X₁ X₂ : Scheme.{u}}

/-- The stalk maps of a morphism over `Spec k` are `k`-algebra maps for the structures given by
`Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver`. -/
lemma stalkMap_comp_stalkAlgebraOver (f : X₁ ⟶ X₂) (p₂ : X₂ ⟶ Spec (.of k)) (x : X₁) :
    Spec.preimage (X₂.fromSpecStalk (f x) ≫ p₂) ≫ f.stalkMap x =
      Spec.preimage (X₁.fromSpecStalk x ≫ f ≫ p₂) := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc]

/-- An isomorphism of stalks over `k` along a morphism over `Spec k`. -/
def stalkAlgEquivOfIsIso (f : X₁ ⟶ X₂) (p₂ : X₂ ⟶ Spec (.of k)) (x : X₁)
    [IsIso (f.stalkMap x)] :
    letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p₂ (f x)
    letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver (f ≫ p₂) x
    X₂.presheaf.stalk (f x) ≃ₐ[k] X₁.presheaf.stalk x :=
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p₂ (f x)
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver (f ≫ p₂) x
  { (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv with
    commutes' := fun c ↦ by
      have h := congrArg (fun φ ↦ φ.hom c) (stalkMap_comp_stalkAlgebraOver f p₂ x)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h }

/-- Ordinary double points are transported along morphisms over `Spec k` with an invertible
stalk map, such as open immersions and isomorphisms. -/
lemma isOrdinaryDoublePoint_comp_iff (f : X₁ ⟶ X₂) (p₂ : X₂ ⟶ Spec (.of k)) (x : X₁)
    [IsIso (f.stalkMap x)] :
    IsOrdinaryDoublePoint (f ≫ p₂) x ↔ IsOrdinaryDoublePoint p₂ (f x) := by
  let := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p₂ (f x)
  let := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver (f ≫ p₂) x
  let σ := stalkAlgEquivOfIsIso f p₂ x
  let τ := (QuotientPowEquiv.ofAlgEquivOfMapEq σ _ _
    (map_maximalIdeal_algEquiv σ)).adicCompletionEquiv
  exact ⟨fun ⟨e⟩ ↦ ⟨τ.trans e⟩, fun ⟨e⟩ ↦ ⟨τ.symm.trans e⟩⟩

end Transport

section SpecModel

/-- For a `K`-algebra `A`, the `K`-algebra structure on the stalks of `Spec A` over `Spec K`
factors through `A`. -/
lemma stalkAlgebraOver_spec_algebraMap (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (x : Spec (CommRingCat.of A)) :
    Spec.preimage ((Spec (CommRingCat.of A)).fromSpecStalk x ≫
        Spec.map (CommRingCat.ofHom (algebraMap K A))) =
      CommRingCat.ofHom (algebraMap K A) ≫ StructureSheaf.toStalk A x := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  exact (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (Spec.fromSpecStalk_eq' (CommRingCat.of A) x)).trans (Spec.map_comp _ _).symm

/-- The affine case of the base change of ordinary double points: for a noetherian `K`-algebra
`A`, a field extension `k` of `K` and a point `q` of `Spec (k ⊗[K] A)` over an ordinary double
point of `Spec A`, the point `q` is an ordinary double point of `Spec (k ⊗[K] A)` over `k`. -/
theorem isOrdinaryDoublePoint_spec_tensor (K k : Type u) [Field K] [Field k] [Algebra K k]
    (A : Type u) [CommRing A] [Algebra K A] [IsNoetherianRing A]
    (q : Spec (CommRingCat.of (k ⊗[K] A)))
    (h : IsOrdinaryDoublePoint (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A).toRingHom) q)) :
    IsOrdinaryDoublePoint (Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A)))) q := by
  set p := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A).toRingHom) q with hp
  let P : PrimeSpectrum A := p
  let Q : PrimeSpectrum (k ⊗[K] A) := q
  have hpq : Q.asIdeal.comap (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A) =
      P.asIdeal := rfl
  let iA := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) p
  let iB := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver
    (Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A)))) q
  obtain ⟨e⟩ := h
  let jA : Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra A P
  let jB : Algebra (k ⊗[K] A) ((Spec (CommRingCat.of (k ⊗[K] A))).presheaf.stalk q) :=
    StructureSheaf.stalkAlgebra (k ⊗[K] A) Q
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk p) P.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A P
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of (k ⊗[K] A))).presheaf.stalk q)
      Q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (k ⊗[K] A) Q
  have : IsScalarTower K A ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (stalkAlgebraOver_spec_algebraMap K A p))
  have : IsScalarTower k (k ⊗[K] A) ((Spec (CommRingCat.of (k ⊗[K] A))).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
      (stalkAlgebraOver_spec_algebraMap k (k ⊗[K] A) q))
  have : IsNoetherianRing ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  exact nonempty_adicCompletion_baseChange_nodeRing K k P.asIdeal _ e Q.asIdeal hpq _

end SpecModel

section Square

variable {K k : Type u} [Field K] [Field k] [Algebra K k]

/-- Base change of ordinary double points along `Spec k ⟶ Spec K` for `Spec A`. -/
lemma isOrdinaryDoublePoint_of_isPullback_spec (A : Type u) [CommRing A] [Algebra K A]
    [IsNoetherianRing A] {P : Scheme.{u}} {a : P ⟶ Spec (.of A)} {b : P ⟶ Spec (.of k)}
    (h : IsPullback a b (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K k))))
    (y : P) (hy : IsOrdinaryDoublePoint (Spec.map (CommRingCat.ofHom (algebraMap K A))) (a y)) :
    IsOrdinaryDoublePoint b y := by
  let e : P ≅ Spec (.of (k ⊗[K] A)) := h.flip.isoPullback ≪≫ pullbackSpecIso K k A
  have hb : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A))) = b := by
    simp only [e, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst',
      IsPullback.isoPullback_hom_fst]
  have ha : e.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A).toRingHom) = a := by
    rw [Iso.trans_hom, Category.assoc]
    erw [pullbackSpecIso_hom_snd]
    exact IsPullback.isoPullback_hom_snd _
  rw [← hb, isOrdinaryDoublePoint_comp_iff]
  apply isOrdinaryDoublePoint_spec_tensor K k A
  rw [← Scheme.Hom.comp_apply, ha]
  exact hy

/-- Ordinary double points are preserved by base change along an extension of fields: in a
cartesian square `P = Y ×_{Spec K} Spec k` with `Y` locally of finite type over `K`, a point of
`P` over an ordinary double point of `Y` is an ordinary double point of `P` over `k`. -/
theorem isOrdinaryDoublePoint_of_isPullback {Y P : Scheme.{u}} {p : Y ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] {a : P ⟶ Y} {b : P ⟶ Spec (.of k)}
    (h : IsPullback a b p (Spec.map (CommRingCat.ofHom (algebraMap K k))))
    (y : P) (hy : IsOrdinaryDoublePoint p (a y)) : IsOrdinaryDoublePoint b y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a y)) isOpen_univ
  change Y.Opens at U
  have : IsAffine U := hU
  let y' : (a ⁻¹ᵁ U).toScheme := ⟨y, hyU⟩
  let asm := Langlands.AlgebraicGeometry.SchemeFiberGeometry.affineStructureMap (U.ι ≫ p)
  let instA : Algebra K Γ(U.toScheme, ⊤) := asm.hom.toAlgebra
  have : Algebra.FiniteType K Γ(U.toScheme, ⊤) :=
    Langlands.AlgebraicGeometry.SchemeFiberGeometry.affineStructureMap_finiteType (U.ι ≫ p)
  have instN : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    Algebra.FiniteType.isNoetherianRing K Γ(U.toScheme, ⊤)
  have hiso : U.toScheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K Γ(U.toScheme, ⊤))) = U.ι ≫ p :=
    Langlands.AlgebraicGeometry.SchemeFiberGeometry.isoSpec_hom_affineStructureMap (U.ι ≫ p)
  have sq1 : IsPullback (a ∣_ U) ((a ⁻¹ᵁ U).ι ≫ b) (U.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
    (isPullback_morphismRestrict a U).paste_vert h
  have sq2 : IsPullback U.toScheme.isoSpec.hom (U.ι ≫ p)
      (Spec.map (CommRingCat.ofHom (algebraMap K Γ(U.toScheme, ⊤)))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hiso]⟩
  have sq3 := sq1.paste_horiz sq2
  rw [Category.comp_id] at sq3
  have hz : U.ι ((a ∣_ U) y') = a y := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rfl
  have h1 : IsOrdinaryDoublePoint (U.ι ≫ p) ((a ∣_ U) y') :=
    (isOrdinaryDoublePoint_comp_iff U.ι p _).mpr (hz ▸ hy)
  have h2 : IsOrdinaryDoublePoint (U.toScheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K Γ(U.toScheme, ⊤)))) ((a ∣_ U) y') := hiso ▸ h1
  have hy' : IsOrdinaryDoublePoint (Spec.map (CommRingCat.ofHom
      (algebraMap K Γ(U.toScheme, ⊤)))) ((a ∣_ U ≫ U.toScheme.isoSpec.hom) y') := by
    rw [Scheme.Hom.comp_apply]
    exact (isOrdinaryDoublePoint_comp_iff _ _ _).mp h2
  exact (isOrdinaryDoublePoint_comp_iff (a ⁻¹ᵁ U).ι b y').mp
    (@isOrdinaryDoublePoint_of_isPullback_spec K k _ _ _ Γ(U.toScheme, ⊤) _ instA instN
      _ _ _ sq3 y' hy')

end Square

end Langlands.AbelianScheme
