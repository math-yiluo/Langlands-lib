import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Group.GL.UpperCorrectionHaar

/-! # Covers of `GL_r` over isomorphic fields: groups and topologies

Let `e : F ≃+* F'` be a ring isomorphism of fields and `Φ : E ≃* E'` an isomorphism of groups
lying over `GL_r(e)` for given projections `E → GL_r(F)` and `E' → GL_r(F')`. This module
transports the structures attached to covers of `GL_r` along `Φ`: an open local splitting of
`E'` pulls back to one of `E` for which `Φ` is a homeomorphism, and `Φ` matches the lifted
standard (singleton block) parabolic subgroups, their Levi factors and radicals, and the lifted
opposite radicals.
-/

noncomputable section

open Filter Topology

namespace Langlands.KazhdanPatterson

universe u v

namespace LocalSplitData

variable {E E' G G' : Type*} [Group E] [Group E'] [Group G] [Group G'] [TopologicalSpace G]
  [TopologicalSpace G'] {π : E →* G} {π' : E' →* G'}
  (Φ : E ≃* E') (θ : G ≃ₜ* G') (hΦ : ∀ x, π' (Φ x) = θ (π x)) (D' : LocalSplitData π')

/-- The restriction of `θ` from the preimage of the base of `D'` to that base. -/
def comapBaseHom :
    (D'.base.comap (θ : G →* G') θ.continuous) →* D'.base where
  toFun u := ⟨θ (u : G), u.property⟩
  map_one' := Subtype.ext (map_one θ)
  map_mul' u w := Subtype.ext (map_mul θ (u : G) (w : G))

theorem continuous_comapBaseHom : Continuous (comapBaseHom θ D') :=
  ((θ.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The inverse of `comapBaseHom`. -/
def comapBaseInv : D'.base → (D'.base.comap (θ : G →* G') θ.continuous) :=
  fun u => ⟨θ.symm u, by
    change θ (θ.symm u) ∈ D'.base
    rw [θ.apply_symm_apply]
    exact u.property⟩

theorem continuous_comapBaseInv : Continuous (comapBaseInv θ D') :=
  ((θ.symm.continuous.comp continuous_subtype_val).subtype_mk _)

theorem comapBaseHom_comapBaseInv (u : D'.base) : comapBaseHom θ D' (comapBaseInv θ D' u) = u :=
  Subtype.ext (θ.apply_symm_apply _)

/-- The pullback of an open local splitting along an isomorphism `Φ` lying over a topological
group isomorphism `θ`: the base is the preimage of the base and the lift is
`Φ⁻¹ ∘ lift' ∘ θ`. -/
def comap : LocalSplitData π where
  base := D'.base.comap (θ : G →* G') θ.continuous
  lift := Φ.symm.toMonoidHom.comp (D'.lift.comp (comapBaseHom θ D'))
  projects u := by
    apply θ.injective
    change θ (π (Φ.symm (D'.lift (comapBaseHom θ D' u)))) = θ u
    rw [← hΦ, Φ.apply_symm_apply, D'.projects]
    rfl
  conjugate_range x := by
    obtain ⟨V, hV, hVx⟩ := D'.conjugate_range (Φ x)
    refine ⟨comapBaseHom θ D' ⁻¹' V,
      (continuous_comapBaseHom θ D').continuousAt.preimage_mem_nhds (by rwa [map_one]), ?_⟩
    intro u hu
    obtain ⟨w, hw⟩ := hVx _ hu
    refine ⟨comapBaseInv θ D' w, ?_⟩
    apply Φ.injective
    change Φ (Φ.symm (D'.lift (comapBaseHom θ D' (comapBaseInv θ D' w)))) =
      Φ (x * Φ.symm (D'.lift (comapBaseHom θ D' u)) * x⁻¹)
    rw [Φ.apply_symm_apply, comapBaseHom_comapBaseInv, hw, map_mul, map_mul, map_inv,
      Φ.apply_symm_apply]

theorem comap_lift (u : (comap Φ θ hΦ D').base) :
    (comap Φ θ hΦ D').lift u = Φ.symm (D'.lift (comapBaseHom θ D' u)) := rfl

variable [IsTopologicalGroup G] [IsTopologicalGroup G']

/-- `Φ` is continuous for the pulled-back topology. -/
theorem continuous_comap : @Continuous E E' (comap Φ θ hΦ D').topology D'.topology Φ := by
  let : TopologicalSpace E := (comap Φ θ hΦ D').topology
  let : TopologicalSpace E' := D'.topology
  have : IsTopologicalGroup E := (comap Φ θ hΦ D').isTopologicalGroup
  have : IsTopologicalGroup E' := D'.isTopologicalGroup
  apply continuous_of_continuousAt_one Φ.toMonoidHom
  change Filter.map Φ (𝓝 1) ≤ 𝓝 (Φ 1)
  rw [map_one, (comap Φ θ hΦ D').nhds_one_eq_map_lift, D'.nhds_one_eq_map_lift, Filter.map_map]
  have h : (Φ ∘ (comap Φ θ hΦ D').lift) = D'.lift ∘ comapBaseHom θ D' :=
    funext fun u => Φ.apply_symm_apply _
  rw [h]
  have := (continuous_comapBaseHom θ D').tendsto 1
  rw [map_one] at this
  exact Filter.tendsto_map.comp this

/-- `Φ⁻¹` is continuous for the pulled-back topology. -/
theorem continuous_comap_symm :
    @Continuous E' E D'.topology (comap Φ θ hΦ D').topology Φ.symm := by
  let : TopologicalSpace E := (comap Φ θ hΦ D').topology
  let : TopologicalSpace E' := D'.topology
  have : IsTopologicalGroup E := (comap Φ θ hΦ D').isTopologicalGroup
  have : IsTopologicalGroup E' := D'.isTopologicalGroup
  apply continuous_of_continuousAt_one Φ.symm.toMonoidHom
  change Filter.map Φ.symm (𝓝 1) ≤ 𝓝 (Φ.symm 1)
  rw [map_one, (comap Φ θ hΦ D').nhds_one_eq_map_lift, D'.nhds_one_eq_map_lift, Filter.map_map]
  have h : (Φ.symm ∘ D'.lift) = (comap Φ θ hΦ D').lift ∘ comapBaseInv θ D' := by
    funext u
    change Φ.symm (D'.lift u) = Φ.symm (D'.lift (comapBaseHom θ D' (comapBaseInv θ D' u)))
    rw [comapBaseHom_comapBaseInv]
  rw [h]
  have h1 : comapBaseInv θ D' 1 = 1 := Subtype.ext (map_one θ.symm)
  have := (continuous_comapBaseInv θ D').tendsto 1
  rw [h1] at this
  exact Filter.tendsto_map.comp this

/-- `Φ` as an isomorphism of topological groups for the pulled-back topology. -/
def comapContinuousMulEquiv :
    letI := (comap Φ θ hΦ D').topology
    letI := D'.topology
    E ≃ₜ* E' :=
  letI := (comap Φ θ hΦ D').topology
  letI := D'.topology
  { Φ with
    continuous_toFun := continuous_comap Φ θ hΦ D'
    continuous_invFun := continuous_comap_symm Φ θ hΦ D' }

end LocalSplitData

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

section GeneralLinear

variable {F : Type u} {F' : Type v} [Field F] [Field F'] (e : F ≃+* F') {r : ℕ}

/-- `GL_r(e)` for a ring isomorphism `e`, as a group isomorphism. -/
def generalLinearRingEquiv : GeneralLinear r F ≃* GeneralLinear r F' where
  toFun := Matrix.GeneralLinearGroup.map e.toRingHom
  invFun := Matrix.GeneralLinearGroup.map e.symm.toRingHom
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' := map_mul _

@[simp]
theorem generalLinearRingEquiv_apply (g : GeneralLinear r F) (i j : Fin r) :
    generalLinearRingEquiv e g i j = e (g i j) := rfl

theorem generalLinearRingEquiv_eq_map (g : GeneralLinear r F) :
    generalLinearRingEquiv e g = Matrix.GeneralLinearGroup.map e.toRingHom g := rfl

theorem generalLinearRingEquiv_symm (g : GeneralLinear r F') :
    (generalLinearRingEquiv e).symm g = generalLinearRingEquiv e.symm g := rfl

theorem generalLinearRingEquiv_diagonalUnits (t : Fin r → Fˣ) :
    generalLinearRingEquiv e (diagonalUnits t) =
      diagonalUnits (fun i => Units.map e.toMonoidHom (t i)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.diagonal_apply_ne _ h]

theorem generalLinearRingEquiv_permutation (w : Equiv.Perm (Fin r)) :
    generalLinearRingEquiv e (GeneralLinear.permutation r F w) =
      GeneralLinear.permutation r F' w := by
  ext i j
  rw [generalLinearRingEquiv_apply, GeneralLinear.permutation_entry,
    GeneralLinear.permutation_entry]
  split_ifs <;> simp

theorem generalLinearRingEquiv_mem_parabolic_iff (g : GeneralLinear r F) :
    generalLinearRingEquiv e g ∈ (singletons r).parabolic F' ↔
      g ∈ (singletons r).parabolic F := by
  rw [BlockShape.singletons_mem_parabolic_iff, BlockShape.singletons_mem_parabolic_iff]
  constructor
  · intro h i j hij
    have := h hij
    simpa using this
  · intro h i j hij
    change e (g i j) = 0
    rw [show g i j = 0 from h hij, map_zero]

theorem generalLinearRingEquiv_mem_upperUnipotent_iff (g : GeneralLinear r F) :
    generalLinearRingEquiv e g ∈ GeneralLinear.upperUnipotent r F' ↔
      g ∈ GeneralLinear.upperUnipotent r F := by
  change ((generalLinearRingEquiv e g).val.IsUpperTriangular ∧
      ∀ i, generalLinearRingEquiv e g i i = 1) ↔ (g.val.IsUpperTriangular ∧ ∀ i, g i i = 1)
  have hT : (generalLinearRingEquiv e g).val.IsUpperTriangular ↔ g.val.IsUpperTriangular := by
    constructor
    · intro h i j hij
      have := h hij
      simpa using this
    · intro h i j hij
      change e (g i j) = 0
      rw [show g i j = 0 from h hij, map_zero]
  rw [hT]
  simp only [generalLinearRingEquiv_apply, map_eq_one_iff e e.injective]

theorem generalLinearRingEquiv_mem_unipotentSubgroup_iff (g : GeneralLinear r F) :
    generalLinearRingEquiv e g ∈ (singletons r).unipotentSubgroup F' ↔
      g ∈ (singletons r).unipotentSubgroup F := by
  rw [BlockShape.singletons_unipotentSubgroup, BlockShape.singletons_unipotentSubgroup]
  exact generalLinearRingEquiv_mem_upperUnipotent_iff e g

theorem generalLinearRingEquiv_mem_oppositeUnipotentSubgroup_iff (g : GeneralLinear r F) :
    generalLinearRingEquiv e g ∈ (singletons r).oppositeUnipotentSubgroup F' ↔
      g ∈ (singletons r).oppositeUnipotentSubgroup F := by
  rw [singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent,
    singletons_oppositeUnipotentSubgroup_eq_lowerUnipotent,
    GeneralLinear.mem_lowerUnipotent_iff, GeneralLinear.mem_lowerUnipotent_iff]
  simp only [generalLinearRingEquiv_apply, map_eq_zero_iff e e.injective,
    map_eq_one_iff e e.injective]

private theorem generalLinearRingEquiv_mem_leviSubgroup {F : Type u} {F' : Type v} [Field F]
    [Field F'] (e : F ≃+* F') {g : GeneralLinear r F} (hg : g ∈ (singletons r).leviSubgroup F) :
    generalLinearRingEquiv e g ∈ (singletons r).leviSubgroup F' := by
  obtain ⟨t, ht⟩ := GeneralLinear.exists_diagonal_of_mem_singletons_leviSubgroup F hg
  apply GeneralLinear.mem_singletons_leviSubgroup_of_diagonal F'
    (t := fun i => Units.map e.toMonoidHom (t i))
  have h : g = diagonalUnits t := Units.ext (by rw [ht, GeneralLinear.Iwasawa.diagonalUnits_val])
  rw [h, generalLinearRingEquiv_diagonalUnits, GeneralLinear.Iwasawa.diagonalUnits_val]

theorem generalLinearRingEquiv_mem_leviSubgroup_iff (g : GeneralLinear r F) :
    generalLinearRingEquiv e g ∈ (singletons r).leviSubgroup F' ↔
      g ∈ (singletons r).leviSubgroup F := by
  constructor
  · intro h
    have := generalLinearRingEquiv_mem_leviSubgroup e.symm h
    rwa [← generalLinearRingEquiv_symm, MulEquiv.symm_apply_apply] at this
  · exact generalLinearRingEquiv_mem_leviSubgroup e

variable [TopologicalSpace F] [TopologicalSpace F']

/-- `GL_r(e)` as an isomorphism of topological groups, for a homeomorphism `e`. -/
def generalLinearContinuousEquiv (he : Continuous e) (he' : Continuous e.symm) :
    GeneralLinear r F ≃ₜ* GeneralLinear r F' where
  toMulEquiv := generalLinearRingEquiv e
  continuous_toFun :=
    Continuous.units_map _ (continuous_id.matrix_map he)
  continuous_invFun :=
    Continuous.units_map _ (continuous_id.matrix_map he')

@[simp]
theorem generalLinearContinuousEquiv_apply (he : Continuous e) (he' : Continuous e.symm)
    (g : GeneralLinear r F) :
    generalLinearContinuousEquiv e he he' g = generalLinearRingEquiv e g := rfl

end GeneralLinear

section Splittings

variable {F : Type u} {F' : Type v} [Field F] [Field F'] (e : F ≃+* F') {r : ℕ}
  {W : Type*} {W' : Type*} [Group W] [Group W'] {q : W →* GeneralLinear r F}
  {q' : W' →* GeneralLinear r F'} (Φ : W ≃* W')
  (hΦ : ∀ x, q' (Φ x) = generalLinearRingEquiv e (q x))
  {S : Subgroup (GeneralLinear r F)} {S' : Subgroup (GeneralLinear r F')}
  (hS : ∀ g, generalLinearRingEquiv e g ∈ S' ↔ g ∈ S)

include hΦ hS in
/-- A unique splitting over `S'` is the transport of any splitting over `S`. -/
theorem splitting_transport (hU : Unique {s : S' →* W' // ∀ a, q' (s a) = a.val})
    (s : {s : S →* W // ∀ a, q (s a) = a.val}) (a : S) :
    Φ (s.val a) = hU.default.val ⟨generalLinearRingEquiv e a, (hS a).mpr a.property⟩ := by
  let inv : S' →* S :=
    { toFun := fun a' => ⟨(generalLinearRingEquiv e).symm a', by
        rw [← hS, MulEquiv.apply_symm_apply]
        exact a'.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  let t : {s : S' →* W' // ∀ a, q' (s a) = a.val} :=
    ⟨Φ.toMonoidHom.comp (s.val.comp inv), fun a' => by
      change q' (Φ (s.val (inv a'))) = a'.val
      rw [hΦ, s.property]
      exact MulEquiv.apply_symm_apply _ _⟩
  have ht : t = hU.default := hU.uniq t
  have h := congrArg (fun t : {s : S' →* W' // ∀ a, q' (s a) = a.val} =>
    t.val ⟨generalLinearRingEquiv e a, (hS a).mpr a.property⟩) ht
  refine Eq.trans ?_ h
  change Φ (s.val a) = Φ (s.val (inv _))
  congr 2
  exact Subtype.ext ((generalLinearRingEquiv e).symm_apply_apply _).symm

include e hΦ hS in
/-- Membership in the ranges of two splittings corresponds under `Φ`. -/
theorem mem_range_splitting_iff (hU : Unique {s : S' →* W' // ∀ a, q' (s a) = a.val})
    (s : {s : S →* W // ∀ a, q (s a) = a.val}) (x : W) :
    Φ x ∈ hU.default.val.range ↔ x ∈ s.val.range := by
  constructor
  · rintro ⟨a', ha'⟩
    have hmem : (generalLinearRingEquiv e).symm a'.val ∈ S := by
      rw [← hS, MulEquiv.apply_symm_apply]
      exact a'.property
    refine ⟨⟨_, hmem⟩, Φ.injective ?_⟩
    rw [splitting_transport e Φ hΦ hS hU s, ← ha']
    congr 1
    exact Subtype.ext (MulEquiv.apply_symm_apply _ _)
  · rintro ⟨a, rfl⟩
    exact ⟨_, (splitting_transport e Φ hΦ hS hU s a).symm⟩

end Splittings

section LeviPreimage

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {F' : Type v} [Field F] [Field F'] (e : F ≃+* F') {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear r F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))

include hΦ in
theorem map_mem_leviPreimage_iff (x : σ.Extension) :
    Φ x ∈ leviPreimage (singletons r) σ' ↔ x ∈ leviPreimage (singletons r) σ := by
  change projection σ' (Φ x) ∈ (singletons r).leviSubgroup F' ↔
    projection σ x ∈ (singletons r).leviSubgroup F
  rw [hΦ]
  exact generalLinearRingEquiv_mem_leviSubgroup_iff e _

/-- The restriction of `Φ` to the preimages of the diagonal torus. -/
def leviPreimageEquiv : leviPreimage (singletons r) σ ≃* leviPreimage (singletons r) σ' where
  toFun x := ⟨Φ x, (map_mem_leviPreimage_iff e Φ hΦ x).mpr x.property⟩
  invFun x := ⟨Φ.symm x, (map_mem_leviPreimage_iff e Φ hΦ _).mp (by
    rw [Φ.apply_symm_apply]
    exact x.property)⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply _)
  right_inv x := Subtype.ext (Φ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul Φ _ _)

@[simp]
theorem leviPreimageEquiv_apply (x : leviPreimage (singletons r) σ) :
    (leviPreimageEquiv e Φ hΦ x : σ'.Extension) = Φ x := rfl

@[simp]
theorem leviPreimageEquiv_symm_apply (x : leviPreimage (singletons r) σ') :
    ((leviPreimageEquiv e Φ hΦ).symm x : σ.Extension) = Φ.symm x := rfl

end LeviPreimage

section Cover

open ClosedSemidirect (Triple)

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {F' : Type v} [Field F] [Field F'] [ValuativeRel F] [ValuativeRel F']
  [TopologicalSpace F] [TopologicalSpace F'] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField F'] (e : F ≃+* F') {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear r F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))

variable (D : LocalSplitData (projection σ)) (D' : LocalSplitData (projection σ'))
  (hn : (n : F) ≠ 0) (hn' : (n : F') ≠ 0)

include hΦ in
theorem map_mem_kpParabolicTriple_M_iff (x : σ.Extension) :
    Φ x ∈ @Triple.M _ _ D'.topology (kpParabolicTriple σ' D' hn' (singletons r)) ↔
      x ∈ @Triple.M _ _ D.topology (kpParabolicTriple σ D hn (singletons r)) :=
  map_mem_leviPreimage_iff e Φ hΦ x

include hΦ in
theorem map_mem_kpParabolicTriple_P_iff (x : σ.Extension) :
    Φ x ∈ @Triple.P _ _ D'.topology (kpParabolicTriple σ' D' hn' (singletons r)) ↔
      x ∈ @Triple.P _ _ D.topology (kpParabolicTriple σ D hn (singletons r)) := by
  change projection σ' (Φ x) ∈ (singletons r).parabolic F' ↔
    projection σ x ∈ (singletons r).parabolic F
  rw [hΦ]
  exact generalLinearRingEquiv_mem_parabolic_iff e _

include hΦ in
theorem map_mem_kpParabolicTriple_U_iff (x : σ.Extension) :
    Φ x ∈ @Triple.U _ _ D'.topology (kpParabolicTriple σ' D' hn' (singletons r)) ↔
      x ∈ @Triple.U _ _ D.topology (kpParabolicTriple σ D hn (singletons r)) := by
  change Φ x ∈ (blockUnipotentSplitting (singletons r) n hn' (projection σ')
      (NormalizedTwoCocycle.Extension.projection_surjective σ') σ'.ker_projection_le_center
      (σ'.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val.range ↔
    x ∈ (blockUnipotentSplitting (singletons r) n hn (projection σ)
      (NormalizedTwoCocycle.Extension.projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val.range
  exact mem_range_splitting_iff e Φ hΦ (generalLinearRingEquiv_mem_unipotentSubgroup_iff e) _ _ x

include hΦ in
theorem map_mem_kpOppositeParabolicTriple_U_iff (x : σ.Extension) :
    Φ x ∈ @Triple.U _ _ D'.topology (kpOppositeParabolicTriple σ' D' hn' (singletons r)) ↔
      x ∈ @Triple.U _ _ D.topology (kpOppositeParabolicTriple σ D hn (singletons r)) := by
  change Φ x ∈ (oppositeBlockUnipotentSplitting (singletons r) n hn'
      (NormalizedTwoCocycle.Extension.projection_surjective σ') σ'.ker_projection_le_center
      (σ'.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val.range ↔
    x ∈ (oppositeBlockUnipotentSplitting (singletons r) n hn
      (NormalizedTwoCocycle.Extension.projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default.val.range
  exact mem_range_splitting_iff e Φ hΦ
    (generalLinearRingEquiv_mem_oppositeUnipotentSubgroup_iff e) _ _ x

include hΦ in
theorem map_mem_kpIntertwiningSubgroup_iff (g x : σ.Extension) :
    Φ x ∈ kpIntertwiningSubgroup σ' D' hn' (Φ g) ↔ x ∈ kpIntertwiningSubgroup σ D hn g := by
  change (Φ x ∈ @Triple.U _ _ D'.topology (kpParabolicTriple σ' D' hn' (singletons r)) ∧
      (Φ g)⁻¹ * Φ x * (Φ g)⁻¹⁻¹ ∈
        @Triple.U _ _ D'.topology (kpOppositeParabolicTriple σ' D' hn' (singletons r))) ↔
    (x ∈ @Triple.U _ _ D.topology (kpParabolicTriple σ D hn (singletons r)) ∧
      g⁻¹ * x * g⁻¹⁻¹ ∈ @Triple.U _ _ D.topology (kpOppositeParabolicTriple σ D hn (singletons r)))
  have h : (Φ g)⁻¹ * Φ x * (Φ g)⁻¹⁻¹ = Φ (g⁻¹ * x * g⁻¹⁻¹) := by
    simp only [map_mul, map_inv]
  rw [h, map_mem_kpParabolicTriple_U_iff e Φ hΦ D D' hn hn',
    map_mem_kpOppositeParabolicTriple_U_iff e Φ hΦ D D' hn hn']

end Cover

end Langlands.KazhdanPatterson
