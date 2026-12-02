import Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle

/-!
# Comparing vanishing-cycles triangles over the two geometric generic fibres

The specialization comparison extends to the chosen cone triangles over the identity on the
special fibre. Conjugation by comparison morphisms transports a morphism between the source
triangles to one between the target triangles, also when a shift-compatible functor is applied
to the source.
-/

noncomputable section

universe u


open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Conj

variable {D : Type*} [Category D] [HasShift D ℤ]

/-- A morphism of triangles `θ : T₁ ⟶ T₂` conjugated by morphisms of triangles `ψ₁ : T₁ ⟶ U₁`
(an isomorphism) and `ψ₂ : T₂ ⟶ U₂`: for given first two components `a₁`, `a₂` compatible with
`θ` under `ψ₁` and `ψ₂`, there is a morphism `U₁ ⟶ U₂` with these components whose third
component is compatible with that of `θ`. -/
theorem Triangle.exists_hom_of_isIso_conj {T₁ T₂ U₁ U₂ : Triangle D} (ψ₁ : T₁ ⟶ U₁) [IsIso ψ₁]
    (ψ₂ : T₂ ⟶ U₂) (θ : T₁ ⟶ T₂) (a₁ : U₁.obj₁ ⟶ U₂.obj₁) (a₂ : U₁.obj₂ ⟶ U₂.obj₂)
    (h₁ : ψ₁.hom₁ ≫ a₁ = θ.hom₁ ≫ ψ₂.hom₁) (h₂ : ψ₁.hom₂ ≫ a₂ = θ.hom₂ ≫ ψ₂.hom₂) :
    ∃ θ' : U₁ ⟶ U₂, θ'.hom₁ = a₁ ∧ θ'.hom₂ = a₂ ∧ ψ₁.hom₃ ≫ θ'.hom₃ = θ.hom₃ ≫ ψ₂.hom₃ := by
  refine ⟨inv ψ₁ ≫ θ ≫ ψ₂, ?_, ?_, ?_⟩
  · rw [comp_hom₁, comp_hom₁, ← h₁, ← Category.assoc, ← comp_hom₁, IsIso.inv_hom_id, id_hom₁,
      Category.id_comp]
  · rw [comp_hom₂, comp_hom₂, ← h₂, ← Category.assoc, ← comp_hom₂, IsIso.inv_hom_id, id_hom₂,
      Category.id_comp]
  · rw [comp_hom₃, comp_hom₃, ← Category.assoc, ← comp_hom₃, IsIso.hom_inv_id, id_hom₃,
      Category.id_comp]

end Conj

/-- A comparison `ι_D⁻¹ ≫ P ≫ Ψ_a(ι_C)` built from a natural transformation
`P : Ψ ⋙ E_D ⟶ E_C ⋙ Ψ_a` and isomorphisms `E_C ≅ 𝟭`, `E_D ≅ 𝟭` is natural. -/
theorem comparison_naturality_of_natTrans {C D : Type*} [Category C] [Category D]
    (Ψ Ψa : C ⥤ D) (EC : C ⥤ C) (ED : D ⥤ D) (ιC : EC ≅ 𝟭 C) (ιD : ED ≅ 𝟭 D)
    (P : Ψ ⋙ ED ⟶ EC ⋙ Ψa) {K K' : C} (g : K ⟶ K') :
    (ιD.inv.app (Ψ.obj K) ≫ P.app K ≫ Ψa.map (ιC.hom.app K)) ≫ Ψa.map g =
      Ψ.map g ≫ ιD.inv.app (Ψ.obj K') ≫ P.app K' ≫ Ψa.map (ιC.hom.app K') := by
  have h₁ := ιC.hom.naturality g
  have h₂ := P.naturality g
  have h₃ := ιD.inv.naturality (Ψ.map g)
  simp only [Functor.id_map, Functor.comp_map] at h₁ h₂ h₃
  rw [Category.assoc, Category.assoc, ← Ψa.map_comp, ← h₁, Ψa.map_comp, ← Category.assoc (P.app K),
    ← h₂]
  simp only [Category.assoc]
  rw [← Category.assoc (ιD.inv.app (Ψ.obj K)), ← h₃, Category.assoc]

/-- Components of natural transformations that agree up to `HEq`, between functors that agree, agree
up to `HEq`. -/
theorem app_heq_of_heq {C D : Type*} [Category C] [Category D] {F₁ G₁ F₂ G₂ : C ⥤ D}
    (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂) (hF : F₁ = F₂) (hG : G₁ = G₂) (h : HEq α β) (K : C) :
    HEq (α.app K) (β.app K) := by
  subst hF hG
  cases h
  rfl

variable {k : Type u} [Field k]

theorem nearbyGenericFibreComparison_naturality
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    nearbyGenericFibreComparison Λ ι f K ≫ ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g =
      ((traitNearbyModel ι f).nearbyCycles Λ).map g ≫ nearbyGenericFibreComparison Λ ι f K' :=
  comparison_naturality_of_natTrans ((traitNearbyModel ι f).nearbyCycles Λ)
    ((algebraicTraitNearbyModel ι f).nearbyCycles Λ) L((𝟙 (strictChart ι f))^*⟦Λ⟧)
    L((𝟙 (strictChartSpecial ι f))^*⟦Λ⟧) (leftDerivedUpperStarId Λ (strictChart ι f))
    (leftDerivedUpperStarId Λ (strictChartSpecial ι f))
    ((algebraicGenericFibreHom ι f).pullbackExchange Λ) g


section Generic

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism of distinguished triangles whose first two components are isomorphisms is an
isomorphism. -/
theorem Triangle.isIso_of_isIso₁₂ {T₁ T₂ : Triangle D} (θ : T₁ ⟶ T₂) (h₁ : T₁ ∈ distTriang D)
    (h₂ : T₂ ∈ distTriang D) (e₁ : IsIso θ.hom₁) (e₂ : IsIso θ.hom₂) : IsIso θ :=
  Triangle.isIso_of_isIsos θ e₁ e₂ (isIso₃_of_isIso₁₂ θ h₁ h₂ e₁ e₂)

end Generic

section ConjThird

variable {D : Type*} [Category D] [HasShift D ℤ]

/-- `Triangle.exists_hom_of_isIso_conj` with the third components of `ψ₁`, `θ` and `ψ₂` given by
equations. -/
theorem Triangle.exists_hom_of_isIso_conj' {T₁ T₂ U₁ U₂ : Triangle D} (ψ₁ : T₁ ⟶ U₁) [IsIso ψ₁]
    (ψ₂ : T₂ ⟶ U₂) (θ : T₁ ⟶ T₂) (a₁ : U₁.obj₁ ⟶ U₂.obj₁) (a₂ : U₁.obj₂ ⟶ U₂.obj₂)
    (h₁ : ψ₁.hom₁ ≫ a₁ = θ.hom₁ ≫ ψ₂.hom₁) (h₂ : ψ₁.hom₂ ≫ a₂ = θ.hom₂ ≫ ψ₂.hom₂)
    {p : T₁.obj₃ ⟶ U₁.obj₃} {q : T₁.obj₃ ⟶ T₂.obj₃} {r : T₂.obj₃ ⟶ U₂.obj₃}
    (hp : ψ₁.hom₃ = p) (hq : θ.hom₃ = q) (hr : ψ₂.hom₃ = r) :
    ∃ θ' : U₁ ⟶ U₂, θ'.hom₁ = a₁ ∧ θ'.hom₂ = a₂ ∧ p ≫ θ'.hom₃ = q ≫ r := by
  subst hp hq hr
  exact Triangle.exists_hom_of_isIso_conj ψ₁ ψ₂ θ a₁ a₂ h₁ h₂

omit [HasShift D ℤ] in
/-- `m ≫ x = y ≫ n` when `m` and `n` are identities and `x = y`. -/
theorem comp_eq_comp_of_eq_id {P Q : D} {m : P ⟶ P} {n : Q ⟶ Q} {x y : P ⟶ Q}
    (hm : m = 𝟙 P) (hn : n = 𝟙 Q) (hxy : x = y) : m ≫ x = y ≫ n := by
  rw [hm, hn, hxy, Category.id_comp, Category.comp_id]

omit [HasShift D ℤ] in
/-- A commutative square transported along equations of its four sides. -/
theorem comp_eq_comp_of_eq {P Q Q' R : D} {m m' : P ⟶ Q} {x x' : Q ⟶ R} {y y' : P ⟶ Q'}
    {n n' : Q' ⟶ R} (hm : m = m') (hx : x = x') (hy : y = y') (hn : n = n')
    (h : m' ≫ x' = y' ≫ n') : m ≫ x = y ≫ n := by
  subst hm hx hy hn
  exact h

private theorem isIso_third_of_isIso_hom {T U : Triangle D} (θ : T ⟶ U) [IsIso θ]
    {v : T.obj₃ ⟶ U.obj₃} (h : θ.hom₃ = v) : IsIso v :=
  h ▸ (inferInstance : IsIso θ.hom₃)

end ConjThird

section ChosenCones

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private theorem exists_chosenCoconeTriangle_hom {P Q Q' : D}
    (s : P ⟶ Q) (t : P ⟶ Q') (c : Q ⟶ Q') (hc : s ≫ c = t) :
    ∃ θ : chosenCoconeTriangle s ⟶ chosenCoconeTriangle t, θ.hom₁ = 𝟙 P ∧ θ.hom₂ = c :=
  exists_triangle_hom_of_comm (chosenCoconeTriangle_distinguished s)
    (chosenCoconeTriangle_distinguished t) (𝟙 P) c (hc.trans (Category.id_comp t).symm)

private theorem isIso_chosenCoconeTriangle_hom {P Q Q' : D}
    {s : P ⟶ Q} {t : P ⟶ Q'} (θ : chosenCoconeTriangle s ⟶ chosenCoconeTriangle t)
    {c : Q ⟶ Q'} (h₁ : θ.hom₁ = 𝟙 P) (h₂ : θ.hom₂ = c) (hc : IsIso c) :
    IsIso θ :=
  Triangle.isIso_of_isIso₁₂ θ (chosenCoconeTriangle_distinguished s)
    (chosenCoconeTriangle_distinguished t) (h₁.symm ▸ IsIso.id P) (h₂.symm ▸ hc)
/-- Transport a morphism between chosen cone triangles along comparisons that are identities
on the first vertex. The second components form a commutative square, and the transported
third component commutes with the given third components of the comparisons. -/
theorem exists_chosenCoconeTriangle_hom_conj
    {P P' Q Q' R R' : D} {s : P ⟶ Q} {s' : P' ⟶ Q'} {t : P ⟶ R} {t' : P' ⟶ R'}
    {c : Q ⟶ R} {c' : Q' ⟶ R'} {m : P ⟶ P'} {n : Q ⟶ Q'} {n' : R ⟶ R'}
    {p : (chosenCoconeTriangle s).obj₃ ⟶ (chosenCoconeTriangle t).obj₃}
    {p' : (chosenCoconeTriangle s').obj₃ ⟶ (chosenCoconeTriangle t').obj₃}
    {q : (chosenCoconeTriangle s).obj₃ ⟶ (chosenCoconeTriangle s').obj₃}
    (θ : chosenCoconeTriangle s ⟶ chosenCoconeTriangle t) (hθ : IsIso θ)
    (h₁ : θ.hom₁ = 𝟙 P) (h₂ : θ.hom₂ = c) (h₃ : θ.hom₃ = p)
    (θ' : chosenCoconeTriangle s' ⟶ chosenCoconeTriangle t')
    (h₁' : θ'.hom₁ = 𝟙 P') (h₂' : θ'.hom₂ = c') (h₃' : θ'.hom₃ = p')
    (h : ∃ φ : chosenCoconeTriangle s ⟶ chosenCoconeTriangle s',
      φ.hom₁ = m ∧ φ.hom₂ = n ∧ φ.hom₃ = q)
    (hn : c ≫ n' = n ≫ c') :
    ∃ ψ : chosenCoconeTriangle t ⟶ chosenCoconeTriangle t',
      ψ.hom₁ = m ∧ ψ.hom₂ = n' ∧ q ≫ p' = p ≫ ψ.hom₃ := by
  let := hθ
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := h
  obtain ⟨ψ, ψ₁, ψ₂, ψ₃⟩ := Triangle.exists_hom_of_isIso_conj' θ θ' φ m n'
    (comp_eq_comp_of_eq_id h₁ h₁' φ₁.symm)
    (comp_eq_comp_of_eq h₂ rfl φ₂ h₂' hn) h₃ φ₃ h₃'
  exact ⟨ψ, ψ₁, ψ₂, ψ₃.symm⟩

variable {E : Type*} [Category E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- Conjugate a morphism from the image of a chosen cone triangle under a shift-compatible
functor. The comparison at the source is mapped by that functor, so its first component
remains an identity. The equations on the first two components prescribe the new morphism
and yield the indicated compatibility on the third components. -/
theorem exists_chosenCoconeTriangle_hom_mapTriangle_conj
    (F : D ⥤ E) [F.CommShift ℤ]
    {P Q R : D} {P' Q' R' : E} {s : P ⟶ Q} {s' : P' ⟶ Q'} {t : P ⟶ R} {t' : P' ⟶ R'}
    {c : Q ⟶ R} {c' : Q' ⟶ R'} {m m' : F.obj P ⟶ P'} {n : F.obj Q ⟶ Q'}
    {n' : F.obj R ⟶ R'}
    {p : (chosenCoconeTriangle s).obj₃ ⟶ (chosenCoconeTriangle t).obj₃}
    {p' : (chosenCoconeTriangle s').obj₃ ⟶ (chosenCoconeTriangle t').obj₃}
    {q : F.obj (chosenCoconeTriangle s).obj₃ ⟶ (chosenCoconeTriangle s').obj₃}
    (θ : chosenCoconeTriangle s ⟶ chosenCoconeTriangle t) (hθ : IsIso θ)
    (h₁ : θ.hom₁ = 𝟙 P) (h₂ : θ.hom₂ = c) (h₃ : θ.hom₃ = p)
    (θ' : chosenCoconeTriangle s' ⟶ chosenCoconeTriangle t')
    (h₁' : θ'.hom₁ = 𝟙 P') (h₂' : θ'.hom₂ = c') (h₃' : θ'.hom₃ = p')
    (h : ∃ φ : F.mapTriangle.obj (chosenCoconeTriangle s) ⟶ chosenCoconeTriangle s',
      φ.hom₁ = m ∧ φ.hom₂ = n ∧ φ.hom₃ = q)
    (hm : m' = m) (hn : F.map c ≫ n' = n ≫ c') :
    ∃ ψ : F.mapTriangle.obj (chosenCoconeTriangle t) ⟶ chosenCoconeTriangle t',
      ψ.hom₁ = m' ∧ ψ.hom₂ = n' ∧ F.map p ≫ ψ.hom₃ = q ≫ p' := by
  let := hθ
  obtain ⟨φ, φ₁, φ₂, φ₃⟩ := h
  exact Triangle.exists_hom_of_isIso_conj' (F.mapTriangle.map θ) θ' φ m' n'
    (comp_eq_comp_of_eq_id ((congrArg F.map h₁).trans (F.map_id P)) h₁' (hm.trans φ₁.symm))
    (comp_eq_comp_of_eq (congrArg F.map h₂) rfl φ₂ h₂' hn)
    (congrArg F.map h₃) φ₃ h₃'

end ChosenCones

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The specialization square of `NearbyGenericFibreComparisonStatement` extends to a morphism of
vanishing-cycles triangles over the identity and the nearby-cycles comparison. -/
theorem exists_chartVanishingTriangle_hom_algebraic
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (hK : chartSpecialization Λ f K ≫ nearbyGenericFibreComparison Λ ι f K =
      algebraicChartSpecialization Λ f K) :
    ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
      θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
  exists_chosenCoconeTriangle_hom (chartSpecialization Λ f K)
    (algebraicChartSpecialization Λ f K) (nearbyGenericFibreComparison Λ ι f K) hK

/-- A morphism of vanishing-cycles triangles over the identity and an invertible nearby-cycles
comparison is an isomorphism. -/
theorem isIso_chartVanishingTriangle_hom_algebraic
    {K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))}
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K)
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (hN : IsIso (nearbyGenericFibreComparison Λ ι f K)) : IsIso θ :=
  isIso_chosenCoconeTriangle_hom (s := chartSpecialization Λ f K)
    (t := algebraicChartSpecialization Λ f K) θ h₁ h₂ hN

end Chart

namespace VanishingCyclesMaps

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Second clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles: they are invertible. -/
theorem isGenericCompatible_isIso (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))), IsIso (S.generic Λ K) := by
  intro Λ _ _ K
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact isIso_third_of_isIso_hom θ h₃

end VanishingCyclesMaps

end Langlands.Henniart.Laumon
