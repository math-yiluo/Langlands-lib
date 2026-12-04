import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof
import Langlands.Correspondence.LadicInvariantSubspace

/-!
# Morphisms and subsheaves of lisse sheaves over a field, through monodromy

For a field `K` with separable closure `Ω`, the monodromy at `fieldGeometricPoint K Ω` is an
equivalence of arithmetic lisse sheaves on `Spec K` with the continuous representations of
`Ω ≃ₐ[K] Ω` (`fieldMonodromy_isEquivalenceAt`, `fieldGaloisToAut_isHomeomorph`). This module
records the consequences used to transport statements between lisse sheaves and their monodromy:
morphisms are determined by, and exist for, equivariant maps of stalks; equivariant linear
equivalences of stalks come from isomorphisms; a morphism is a monomorphism exactly when its
stalk map is injective; every Galois-stable subspace of a stalk is the stalk of a lisse
subsheaf, and a Galois-stable subspace with a Galois-stable complement is the stalk of a
retract.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

local notation "E" => PadicAlgCl ℓ
local notation "Stalk" => ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K Ω)

section Basic

variable (Ω) in
omit [IsSepClosure K Ω] in
theorem fieldLisseStalkMap_comp {G H L : ProEtale.LisseSheaf ℓ (Spec (.of K))} (f : G ⟶ H)
    (g : H ⟶ L) :
    lisseStalkMap ℓ K Ω (f ≫ g) = lisseStalkMap ℓ K Ω g ∘ₗ lisseStalkMap ℓ K Ω f :=
  ProEtale.lisseStalkMap_comp (fieldGeometricPoint K Ω) f g

variable (Ω) in
omit [IsSepClosure K Ω] in
theorem fieldLisseStalkMap_id (G : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    lisseStalkMap ℓ K Ω (𝟙 G) = LinearMap.id :=
  ProEtale.lisseStalkMap_id (fieldGeometricPoint K Ω) G

variable (Ω) in
omit [IsSepClosure K Ω] in
theorem fieldLisseStalkMap_zero (G H : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    lisseStalkMap ℓ K Ω (0 : G ⟶ H) = 0 :=
  ProEtale.LisseMonodromy.IsEquivalenceAt.lisseStalkMap_eq_zero (t := fieldGeometricPoint K Ω)

/-- The stalk map of a morphism of lisse sheaves intertwines the monodromy representations. -/
theorem lisseStalkMap_fieldMonodromy {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} (f : G ⟶ H)
    (σ : Gal(Ω/K)) (v : Stalk G) :
    lisseStalkMap ℓ K Ω f (fieldMonodromy ℓ K Ω G σ v) =
      fieldMonodromy ℓ K Ω H σ (lisseStalkMap ℓ K Ω f v) :=
  ProEtale.LisseMonodromy.rep_naturality _ _ f (fieldGaloisToAut K Ω σ) v

omit [IsSepClosure K Ω] in
/-- A morphism of lisse sheaves on `Spec K` is determined by its stalk map. -/
theorem fieldLisseHom_ext {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} {a b : G ⟶ H}
    (h : lisseStalkMap ℓ K Ω a = lisseStalkMap ℓ K Ω b) : a = b :=
  (fieldMonodromy_isEquivalenceAt ℓ K Ω).ext_of_lisseStalkMap h

/-- Every equivariant linear map of stalks is the stalk map of a morphism of lisse sheaves. -/
theorem exists_fieldLisseHom {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (f : Stalk G →ₗ[E] Stalk H)
    (hf : ∀ σ v, f (fieldMonodromy ℓ K Ω G σ v) = fieldMonodromy ℓ K Ω H σ (f v)) :
    ∃ a : G ⟶ H, lisseStalkMap ℓ K Ω a = f :=
  (fieldMonodromy_isEquivalenceAt ℓ K Ω).full_comp (fieldGaloisToAut K Ω)
    (fieldGaloisToAut_isHomeomorph K Ω).surjective f hf

/-- The inverse of an equivariant linear equivalence of stalks is equivariant. -/
theorem symm_fieldMonodromy_of_equivariant {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : Stalk G ≃ₗ[E] Stalk H)
    (he : ∀ σ v, e (fieldMonodromy ℓ K Ω G σ v) = fieldMonodromy ℓ K Ω H σ (e v))
    (σ : Gal(Ω/K)) (v : Stalk H) :
    e.symm.toLinearMap (fieldMonodromy ℓ K Ω H σ v) =
      fieldMonodromy ℓ K Ω G σ (e.symm.toLinearMap v) := by
  apply e.injective
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he]

/-- The isomorphism of lisse sheaves with a given equivariant linear equivalence of stalks. -/
def fieldLisseIsoOfLinearEquiv {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : Stalk G ≃ₗ[E] Stalk H)
    (he : ∀ σ v, e (fieldMonodromy ℓ K Ω G σ v) = fieldMonodromy ℓ K Ω H σ (e v)) : G ≅ H where
  hom := (exists_fieldLisseHom ℓ e.toLinearMap he).choose
  inv := (exists_fieldLisseHom ℓ e.symm.toLinearMap
    (symm_fieldMonodromy_of_equivariant ℓ e he)).choose
  hom_inv_id := fieldLisseHom_ext ℓ (Ω := Ω) <| by
    rw [fieldLisseStalkMap_comp, (exists_fieldLisseHom ℓ e.toLinearMap he).choose_spec,
      (exists_fieldLisseHom ℓ e.symm.toLinearMap
        (symm_fieldMonodromy_of_equivariant ℓ e he)).choose_spec, fieldLisseStalkMap_id]
    ext v
    simp
  inv_hom_id := fieldLisseHom_ext ℓ (Ω := Ω) <| by
    rw [fieldLisseStalkMap_comp, (exists_fieldLisseHom ℓ e.toLinearMap he).choose_spec,
      (exists_fieldLisseHom ℓ e.symm.toLinearMap
        (symm_fieldMonodromy_of_equivariant ℓ e he)).choose_spec, fieldLisseStalkMap_id]
    ext v
    simp

theorem lisseStalkMap_fieldLisseIsoOfLinearEquiv_hom {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : Stalk G ≃ₗ[E] Stalk H)
    (he : ∀ σ v, e (fieldMonodromy ℓ K Ω G σ v) = fieldMonodromy ℓ K Ω H σ (e v)) :
    lisseStalkMap ℓ K Ω (fieldLisseIsoOfLinearEquiv ℓ e he).hom = e.toLinearMap :=
  (exists_fieldLisseHom ℓ e.toLinearMap he).choose_spec

/-- The isomorphism of lisse sheaves with a given equivalence of monodromy representations. -/
def fieldLisseIsoOfEquiv {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G)
      (fieldMonodromyRepresentation ℓ K Ω H)) : G ≅ H :=
  fieldLisseIsoOfLinearEquiv ℓ e.toLinearEquiv fun σ v =>
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' σ) v

theorem lisseStalkMap_fieldLisseIsoOfEquiv_hom {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G)
      (fieldMonodromyRepresentation ℓ K Ω H)) (x : Stalk G) :
    lisseStalkMap ℓ K Ω (fieldLisseIsoOfEquiv ℓ e).hom x = e x :=
  LinearMap.congr_fun (lisseStalkMap_fieldLisseIsoOfLinearEquiv_hom ℓ e.toLinearEquiv _) x

omit [IsSepClosure K Ω] in
/-- The stalk map of an isomorphism of lisse sheaves is bijective. -/
theorem lisseStalkMap_bijective_of_isIso {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (f : G ⟶ H) [IsIso f] : Function.Bijective (lisseStalkMap ℓ K Ω f) :=
  ProEtale.lisseStalkMap_bijective (fieldGeometricPoint K Ω) f

/-- The equivalence of monodromy representations given by an isomorphism of lisse sheaves. -/
def fieldMonodromyEquivOfIso {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} (a : G ≅ H) :
    FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G)
      (fieldMonodromyRepresentation ℓ K Ω H) :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (lisseStalkMap ℓ K Ω a.hom) (lisseStalkMap_bijective_of_isIso ℓ a.hom))
    fun σ => LinearMap.ext fun v => lisseStalkMap_fieldMonodromy ℓ a.hom σ v

/-- The equivalence of monodromy representations given by a morphism of lisse sheaves with
bijective stalk map. -/
def fieldMonodromyEquivOfBijective {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} (a : G ⟶ H)
    (ha : Function.Bijective (lisseStalkMap ℓ K Ω a)) :
    FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G)
      (fieldMonodromyRepresentation ℓ K Ω H) :=
  Representation.Equiv.mk (LinearEquiv.ofBijective (lisseStalkMap ℓ K Ω a) ha)
    fun σ => LinearMap.ext fun v => lisseStalkMap_fieldMonodromy ℓ a σ v

theorem fieldMonodromyEquivOfIso_apply {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))} (a : G ≅ H)
    (v : Stalk G) : fieldMonodromyEquivOfIso ℓ (Ω := Ω) a v = lisseStalkMap ℓ K Ω a.hom v :=
  rfl

end Basic

section Subsheaves

omit [IsSepClosure K Ω] in
/-- A morphism of lisse sheaves on `Spec K` is a monomorphism exactly when its stalk map is
injective. -/
theorem mono_iff_injective_lisseStalkMap {G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (f : G ⟶ H) : Mono f ↔ Function.Injective (lisseStalkMap ℓ K Ω f) := by
  constructor
  · intro _
    exact (fieldMonodromy_isEquivalenceAt ℓ K Ω).injective_of_mono f
  · intro hf
    have : Mono f.hom := (fieldMonodromy_isEquivalenceAt ℓ K Ω).mono_of_injective f hf
    exact (ObjectProperty.ι _).mono_of_mono_map this

/-- **Lisse subsheaves.** Every Galois-stable subspace of the stalk of a lisse sheaf on `Spec K`
is the image of the injective stalk map of a morphism of lisse sheaves. -/
theorem exists_fieldLisseSubsheaf (G : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (U : Submodule E (Stalk G)) (hU : ∀ σ, ∀ v ∈ U, fieldMonodromy ℓ K Ω G σ v ∈ U) :
    ∃ (G' : ProEtale.LisseSheaf ℓ (Spec (.of K))) (a : G' ⟶ G),
      Function.Injective (lisseStalkMap ℓ K Ω a) ∧ LinearMap.range (lisseStalkMap ℓ K Ω a) = U := by
  have hU' : ∀ g, ∀ v ∈ U,
      (ProEtale.universalLisseMonodromy ℓ (Spec (.of K)) Ω).rep (fieldGeometricPoint K Ω) G g v ∈
        U := by
    intro g v hv
    obtain ⟨σ, rfl⟩ := (fieldGaloisToAut_isHomeomorph K Ω).surjective g
    exact hU σ v hv
  exact (fieldMonodromy_isEquivalenceAt ℓ K Ω).exists_hom_range_eq ⟨U, hU'⟩

/-- **Retracts.** A Galois-stable subspace `U` of the stalk of a lisse sheaf with a Galois-stable
complement `U'` is the image of the stalk map of a split monomorphism `i`, with a retraction `p`
whose stalk map vanishes on `U'`. -/
theorem exists_fieldLisseRetract (G : ProEtale.LisseSheaf ℓ (Spec (.of K)))
    (U U' : Submodule E (Stalk G)) (hc : IsCompl U U')
    (hU : ∀ σ, ∀ v ∈ U, fieldMonodromy ℓ K Ω G σ v ∈ U)
    (hU' : ∀ σ, ∀ v ∈ U', fieldMonodromy ℓ K Ω G σ v ∈ U') :
    ∃ (G' : ProEtale.LisseSheaf ℓ (Spec (.of K))) (i : G' ⟶ G) (p : G ⟶ G'),
      i ≫ p = 𝟙 G' ∧ Function.Injective (lisseStalkMap ℓ K Ω i) ∧
        LinearMap.range (lisseStalkMap ℓ K Ω i) = U ∧
        ∀ v ∈ U', lisseStalkMap ℓ K Ω p v = 0 := by
  obtain ⟨G', i, hi, hrange⟩ := exists_fieldLisseSubsheaf ℓ G U hU
  have hc' : IsCompl (LinearMap.range (lisseStalkMap ℓ K Ω i)) U' := hrange ▸ hc
  let q : Stalk G →ₗ[E] Stalk G' := LinearMap.linearProjOfIsCompl U' (lisseStalkMap ℓ K Ω i) hi hc'
  have hqi (x : Stalk G') : q (lisseStalkMap ℓ K Ω i x) = x :=
    LinearMap.linearProjOfIsCompl_apply_left U' (lisseStalkMap ℓ K Ω i) hi hc' x
  have hq0 (y : Stalk G) (hy : y ∈ U') : q y = 0 :=
    LinearMap.linearProjOfIsCompl_apply_right' U' (lisseStalkMap ℓ K Ω i) hi hc' y hy
  have hq (σ : Gal(Ω/K)) (v : Stalk G) :
      q (fieldMonodromy ℓ K Ω G σ v) = fieldMonodromy ℓ K Ω G' σ (q v) := by
    obtain ⟨⟨_, x, rfl⟩, ⟨y, hy⟩, hv, -⟩ := Submodule.existsUnique_add_of_isCompl hc' v
    subst hv
    simp only [map_add, hq0 y hy, hq0 _ (hU' σ y hy), add_zero]
    rw [← lisseStalkMap_fieldMonodromy, hqi, hqi]
  obtain ⟨p, hp⟩ := exists_fieldLisseHom ℓ q hq
  refine ⟨G', i, p, ?_, hi, hrange, fun v hv => by rw [hp]; exact hq0 v hv⟩
  apply fieldLisseHom_ext ℓ (Ω := Ω)
  rw [fieldLisseStalkMap_comp, hp, fieldLisseStalkMap_id]
  ext w
  exact hqi w

end Subsheaves

end Langlands.Henniart.Laumon
