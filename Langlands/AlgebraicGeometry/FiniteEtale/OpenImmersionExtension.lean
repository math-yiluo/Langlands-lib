import Langlands.AlgebraicGeometry.EtaleNormalLocallyIrreducible
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricGaloisFiberFunctorProof
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricContinuousActionEquivalenceProof
import Langlands.AlgebraicGeometry.FiniteEtale.Pullback
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup

/-! # Finite étale covers over a dense open subscheme of a normal scheme

For an open immersion `b : X ⟶ S` with `X` nonempty and `S` irreducible, locally Noetherian
and with integrally closed domain stalks, the induced map of finite étale fundamental groups is
surjective, pullback of finite étale covers along `b` is fully faithful, and a finite étale cover
of `X` extends to `S` when the kernel of the map of fundamental groups acts trivially on its
geometric fibre. See `OpenImmersionExtension.md`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped PreGaloisCategory FintypeCatDiscrete

noncomputable section

namespace Langlands.AlgebraicGeometry.FiniteEtale

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cover_notInitial_of_nonempty {S : Scheme.{u}} (Y : Cover S)
    [Nonempty Y.obj.left] (h : IsInitial Y) : False := by
  have hEmpty := isInitial_iff_isEmpty.mp ⟨h.isInitialObj (coverToScheme S) _⟩
  exact hEmpty.false (Classical.choice ‹Nonempty Y.obj.left›)

private def cover_initial_of_empty {S : Scheme.{u}} (Y : Cover S)
    [IsEmpty Y.obj.left] : IsInitial Y := by
  let i : (⊥_ (Cover S)) ⟶ Y := initial.to Y
  have : IsEmpty ((coverToScheme S).obj Y) := ‹IsEmpty Y.obj.left›
  have : IsIso ((coverToScheme S).map i) :=
    AlgebraicGeometry.isIso_of_isEmpty _
  have : IsIso i := isIso_of_reflects_iso i (coverToScheme S)
  exact initialIsInitial.ofIso (asIso i)

private theorem cover_connectedSpace {S : Scheme.{u}} (Y : Cover S)
    [PreGaloisCategory.IsConnected Y] : ConnectedSpace Y.obj.left := by
  have hNonempty : Nonempty Y.obj.left := by
    by_contra h
    have : IsEmpty Y.obj.left := not_nonempty_iff.mp h
    exact PreGaloisCategory.IsConnected.notInitial (cover_initial_of_empty Y)
  refine connectedSpace_iff_clopen.mpr ⟨hNonempty, ?_⟩
  intro s hs
  by_cases he : s = ∅
  · exact Or.inl he
  let V : Y.obj.left.Opens := ⟨s, hs.2⟩
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hs.1)
  let Z : Cover S := cover (V.ι ≫ Y.obj.hom)
  let i : Z ⟶ Y := ObjectProperty.homMk (Over.homMk V.ι)
  have : Mono i := (coverToScheme S).mono_of_mono_map (f := i)
    (inferInstanceAs (Mono V.ι))
  have : Nonempty Z.obj.left := (Set.nonempty_iff_ne_empty.mpr he).to_subtype
  have : IsIso i := PreGaloisCategory.IsConnected.noTrivialComponent Z i
    (cover_notInitial_of_nonempty Z)
  have : IsIso V.ι := inferInstanceAs (IsIso ((coverToScheme S).map i))
  have hV := range_eq_univ V.ι
  rw [Scheme.Opens.range_ι] at hV
  exact Or.inr hV

private theorem cover_isConnected_of_connectedSpace {S : Scheme.{u}} (Y : Cover S)
    [ConnectedSpace Y.obj.left] : PreGaloisCategory.IsConnected Y where
  notInitial := cover_notInitial_of_nonempty Y
  noTrivialComponent Z i _ h := by
    have hNonempty : Nonempty Z.obj.left := by
      by_contra hEmpty
      have : IsEmpty Z.obj.left := not_nonempty_iff.mp hEmpty
      exact h (cover_initial_of_empty Z)
    have hfe : finiteEtale i.hom.left :=
      finiteEtale.of_postcomp (W' := finiteEtale) i.hom.left Y.obj.hom Y.property (by
        rw [Over.w]
        exact Z.property)
    have : IsFinite i.hom.left := hfe.1
    have : Etale i.hom.left := hfe.2
    have : Mono i.hom := preserves_mono_of_preservesLimit (inclusion S) i
    have : Mono i.hom.left := inferInstance
    have : IsClosedImmersion i.hom.left :=
      (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨inferInstance, inferInstance⟩
    have : IsOpenImmersion i.hom.left := IsOpenImmersion.of_flat_of_mono _
    have hr := (connectedSpace_iff_clopen.mp ‹ConnectedSpace Y.obj.left›).2
      (Set.range i.hom.left)
      ⟨i.hom.left.isClosedEmbedding.isClosed_range, IsOpenImmersion.isOpen_range i.hom.left⟩
    have hsurj : Surjective i.hom.left := ⟨Set.range_eq_univ.mp
      (hr.resolve_left (Set.range_nonempty i.hom.left).ne_empty)⟩
    exact (isIso_iff_of_reflects_iso i (coverToScheme S)).mp
      ((isIso_iff_isOpenImmersion_and_surjective i.hom.left).mpr ⟨inferInstance, hsurj⟩)

section Descent

variable {G H : Type*} [Group G] [Group H] (α : G →* H) (hα : Function.Surjective α)
  {Y : Type*} [MulAction G Y]

/-- If the kernel of `α` acts trivially, elements with the same image under `α` act alike. -/
theorem smul_eq_of_map_eq (hY : ∀ g, α g = 1 → ∀ y : Y, g • y = y) {g g' : G}
    (h : α g = α g') (y : Y) : g • y = g' • y := by
  have hk : α (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  calc g • y = g • ((g⁻¹ * g') • y) := by rw [hY _ hk y]
    _ = g' • y := by rw [smul_smul, mul_inv_cancel_left]

/-- The action of `H` on a `G`-set on which the kernel of the surjection `α` acts trivially:
`h` acts as any preimage of `h`. -/
abbrev descendedMulAction (hY : ∀ g, α g = 1 → ∀ y : Y, g • y = y) : MulAction H Y where
  smul h y := Function.surjInv hα h • y
  one_smul y := hY _ (Function.surjInv_eq hα 1) y
  mul_smul h h' y := by
    change Function.surjInv hα (h * h') • y =
      Function.surjInv hα h • Function.surjInv hα h' • y
    rw [smul_smul]
    apply smul_eq_of_map_eq α hY
    rw [map_mul, Function.surjInv_eq hα, Function.surjInv_eq hα, Function.surjInv_eq hα]

theorem descendedMulAction_smul (hY : ∀ g, α g = 1 → ∀ y : Y, g • y = y) (g : G) (y : Y) :
    letI := descendedMulAction α hα hY
    α g • y = g • y :=
  smul_eq_of_map_eq α hY (Function.surjInv_eq hα (α g)) y

theorem descendedMulAction_stabilizer (hY : ∀ g, α g = 1 → ∀ y : Y, g • y = y) (y : Y) :
    letI := descendedMulAction α hα hY
    MulAction.stabilizer H y = (MulAction.stabilizer G y).map α := by
  let := descendedMulAction α hα hY
  ext h
  constructor
  · intro hh
    exact ⟨Function.surjInv hα h, hh, Function.surjInv_eq hα h⟩
  · rintro ⟨g, hg, rfl⟩
    have hg' : g • y = y := hg
    show α g • y = y
    rw [descendedMulAction_smul α hα hY g y, hg']

/-- A continuous action on a discrete set descends continuously along `α` when the kernel acts
trivially and `α` is a continuous surjection from a compact group to a Hausdorff group. -/
theorem descendedMulAction_continuousSMul [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hαc : Continuous α) [TopologicalSpace Y] [DiscreteTopology Y] [ContinuousSMul G Y]
    (hY : ∀ g, α g = 1 → ∀ y : Y, g • y = y) :
    letI := descendedMulAction α hα hY
    ContinuousSMul H Y := by
  let := descendedMulAction α hα hY
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun y => ?_
  rw [descendedMulAction_stabilizer α hα hY y]
  have hopen : IsOpen (MulAction.stabilizer G y : Set G) := stabilizer_isOpen G y
  have : Finite (G ⧸ MulAction.stabilizer G y) := Subgroup.quotient_finite_of_isOpen _ hopen
  have : (MulAction.stabilizer G y).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ((MulAction.stabilizer G y).map α).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective _ hα
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  rw [Subgroup.coe_map]
  exact (((Subgroup.isClosed_of_isOpen _ hopen).isCompact).image hαc).isClosed

end Descent

section FiberComparison

variable {S : Scheme.{u}} [ConnectedSpace S] [IsLocallyNoetherian S]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))

/-- An equivariant map of geometric fibres is induced by a unique morphism of covers. -/
theorem existsUnique_hom_of_fiber_map {Y Z : Cover S} (φ : Fiber s Y → Fiber s Z)
    (hφ : ∀ (g : FundamentalGroup s hs) (y : Fiber s Y), φ (g • y) = g • φ y) :
    ∃! f : Y ⟶ Z, ∀ y : Fiber s Y, y ≫ f.hom = φ y := by
  let : (continuousActionFunctor s hs).IsEquivalence := geometricContinuousActionEquivalence s hs
  let Φ := continuousActionFunctor s hs
  let ψ : Φ.obj Y ⟶ Φ.obj Z := ObjectProperty.homMk
    { hom := FintypeCat.homMk φ
      comm := fun g => by
        ext y
        exact hφ g y }
  refine ⟨Φ.preimage ψ, fun y => ?_, fun f hf => ?_⟩
  · have h := congrArg (fun k : Φ.obj Y ⟶ Φ.obj Z => k.hom.hom y) (Φ.map_preimage ψ)
    exact h
  · apply Φ.map_injective
    rw [Φ.map_preimage]
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    ext y
    exact hf y

/-- An equivariant bijection of geometric fibres comes from an isomorphism of covers. -/
theorem nonempty_iso_of_fiber_equiv {Y Z : Cover S} (e : Fiber s Y ≃ Fiber s Z)
    (he : ∀ (g : FundamentalGroup s hs) (y : Fiber s Y), e (g • y) = g • e y) :
    Nonempty (Y ≅ Z) := by
  let : (continuousActionFunctor s hs).IsEquivalence := geometricContinuousActionEquivalence s hs
  let Φ := continuousActionFunctor s hs
  let ψ : Φ.obj Y ≅ Φ.obj Z := ObjectProperty.isoMk _
    (Action.mkIso (FintypeCat.equivEquivIso e) (fun g => by
      ext y
      exact he g y))
  exact ⟨Φ.preimageIso ψ⟩

end FiberComparison

section PullbackFibers

variable {S X : Scheme.{u}} (b : X ⟶ S) {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ X)

/-- The fibre bijection `pullbackFiberEquiv` is natural in the cover. -/
theorem pullbackFiberEquiv_comp_hom {Y Z : Cover S} (g : Y ⟶ Z) (y : Fiber (t ≫ b) Y) :
    pullbackFiberEquiv b t (t ≫ b) rfl Z (y ≫ g.hom) =
      pullbackFiberEquiv b t (t ≫ b) rfl Y y ≫ ((pullbackFunctor b).map g).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp

end PullbackFibers

section OpenImmersion

variable {S X : Scheme.{u}} [IrreducibleSpace S] [IsLocallyNoetherian S]
  (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s))
  (b : X ⟶ S) [IsOpenImmersion b]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ X)
  (ht : ∀ Y : Cover X, Finite (Fiber t Y)) (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))

omit [IsLocallyNoetherian S] [IsAlgClosed Ω] in
include b t in
/-- The source of an open immersion into an irreducible scheme, with a geometric point, is
irreducible. -/
theorem irreducibleSpace_of_isOpenImmersion_of_point : IrreducibleSpace X := by
  have : Nonempty X := ⟨t (Classical.arbitrary _)⟩
  exact Topology.IsOpenEmbedding.irreducibleSpace (f := b) b.isOpenEmbedding

include hS in
/-- **Surjectivity of monodromy for an open immersion into a normal irreducible scheme.** -/
theorem fundamentalGroupMap_surjective_of_isOpenImmersion :
    Function.Surjective (fundamentalGroupMap b t (t ≫ b) rfl ht hs) := by
  have : IrreducibleSpace X := irreducibleSpace_of_isOpenImmersion_of_point b t
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion b
  obtain ⟨hGS, hFS⟩ := geometricGaloisFiberFunctor (t ≫ b) hs
  obtain ⟨hGT, hFT⟩ := geometricGaloisFiberFunctor t ht
  let F := fiberFunctor (t ≫ b) hs
  let G := FundamentalGroup t ht
  let α := fundamentalGroupMap b t (t ≫ b) rfl ht hs
  let (Y : Cover S) : MulAction G (F.obj Y) := MulAction.compHom (F.obj Y) α
  let : PreGaloisCategory.IsNaturalSMul F G := {
    naturality g _ _ f x := (smul_naturality (t ≫ b) hs f (α g) x).symm
  }
  let (Y : Cover S) : ContinuousSMul G (F.obj Y) :=
    MulAction.continuousSMul_compHom (continuous_fundamentalGroupMap b t (t ≫ b) rfl ht hs)
  have htrans (Y : Cover S) [PreGaloisCategory.IsGalois Y] :
      MulAction.IsPretransitive G (F.obj Y) := by
    let : ConnectedSpace Y.obj.left := cover_connectedSpace Y
    let : IsFinite Y.obj.hom := Y.property.1
    let : Etale Y.obj.hom := Y.property.2
    let : IrreducibleSpace Y.obj.left :=
      EtaleNormalLocallyIrreducible.irreducibleSpace_of_etale Y.obj.hom hS
    let : Surjective Y.obj.hom :=
      ⟨EtaleNormalLocallyIrreducible.surjective_of_isFinite_of_etale Y.obj.hom⟩
    let p := pullback.fst Y.obj.hom b
    let q := pullback.snd Y.obj.hom b
    let : Surjective q := inferInstanceAs (Surjective (pullback.snd Y.obj.hom b))
    let Z : Scheme.{u} := pullback Y.obj.hom b
    let : Nonempty Z := by
      obtain ⟨y, -⟩ := q.surjective (t (Classical.arbitrary _))
      exact ⟨y⟩
    let : IrreducibleSpace Z := p.isOpenEmbedding.irreducibleSpace
    let : ConnectedSpace ((pullbackFunctor b).obj Y).obj.left :=
      inferInstanceAs (ConnectedSpace Z)
    let : PreGaloisCategory.IsConnected ((pullbackFunctor b).obj Y) :=
      cover_isConnected_of_connectedSpace _
    have hOrbit := PreGaloisCategory.FiberFunctor.isPretransitive_of_isConnected
      (fiberFunctor t ht) ((pullbackFunctor b).obj Y)
    let eY := pullbackFiberEquiv b t (t ≫ b) rfl Y
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg⟩ := hOrbit.exists_smul_eq (eY x) (eY y)
    refine ⟨g, eY.injective ?_⟩
    exact (pullbackFiberEquiv_smul b t (t ≫ b) rfl ht hs g Y x).trans hg
  have hα : PreGaloisCategory.toAut F G = α := by
    ext g : 1
    exact fundamentalGroup_ext (fun _ _ => rfl)
  change Function.Surjective α
  rw [← hα]
  exact PreGaloisCategory.toAut_surjective_of_isPretransitive F G htrans

omit [IsAlgClosed Ω] in
omit [IsOpenImmersion b] in
include t hs in
/-- Pullback along `b` is faithful on finite étale covers. -/
theorem pullbackFunctor_map_injective [IsAlgClosed Ω] {Y Z : Cover S} {f f' : Y ⟶ Z}
    (h : (pullbackFunctor b).map f = (pullbackFunctor b).map f') : f = f' := by
  obtain ⟨g, -, hg⟩ := existsUnique_hom_of_fiber_map (t ≫ b) hs (fun y => y ≫ f.hom)
    (fun σ y => (smul_naturality (t ≫ b) hs f σ y).symm)
  rw [hg f (fun _ => rfl), hg f' (fun y => ?_)]
  apply (pullbackFiberEquiv b t (t ≫ b) rfl Z).injective
  rw [pullbackFiberEquiv_comp_hom, pullbackFiberEquiv_comp_hom, h]

include hS t ht hs in
/-- Pullback along `b` is full on finite étale covers. -/
theorem pullbackFunctor_map_surjective {Y Z : Cover S}
    (g : (pullbackFunctor b).obj Y ⟶ (pullbackFunctor b).obj Z) :
    ∃ f : Y ⟶ Z, (pullbackFunctor b).map f = g := by
  have : IrreducibleSpace X := irreducibleSpace_of_isOpenImmersion_of_point b t
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion b
  have hα := fundamentalGroupMap_surjective_of_isOpenImmersion hS b t ht hs
  obtain ⟨f, hf, -⟩ := existsUnique_hom_of_fiber_map (t ≫ b) hs
    (fun y => (pullbackFiberEquiv b t (t ≫ b) rfl Z).symm
      (pullbackFiberEquiv b t (t ≫ b) rfl Y y ≫ g.hom)) (by
      intro σ y
      obtain ⟨τ, rfl⟩ := hα σ
      apply (pullbackFiberEquiv b t (t ≫ b) rfl Z).injective
      rw [Equiv.apply_symm_apply, pullbackFiberEquiv_smul b t (t ≫ b) rfl ht hs τ Z,
        Equiv.apply_symm_apply, pullbackFiberEquiv_smul b t (t ≫ b) rfl ht hs τ Y,
        smul_naturality])
  refine ⟨f, ?_⟩
  obtain ⟨k, -, hk⟩ := existsUnique_hom_of_fiber_map t ht (fun z => z ≫ g.hom)
    (fun σ z => (smul_naturality t ht g σ z).symm)
  rw [hk g (fun _ => rfl), hk ((pullbackFunctor b).map f) (fun z => ?_)]
  obtain ⟨y, rfl⟩ := (pullbackFiberEquiv b t (t ≫ b) rfl Y).surjective z
  rw [← pullbackFiberEquiv_comp_hom, hf y, Equiv.apply_symm_apply]

include hS t ht hs in
/-- Pullback of finite étale covers along `b` is full. -/
theorem pullbackFunctor_full : (pullbackFunctor b).Full :=
  ⟨fun g => pullbackFunctor_map_surjective hS b t ht hs g⟩

omit [IsAlgClosed Ω] in
omit [IsOpenImmersion b] in
include t hs in
/-- Pullback of finite étale covers along `b` is faithful. -/
theorem pullbackFunctor_faithful [IsAlgClosed Ω] : (pullbackFunctor b).Faithful :=
  ⟨fun h => pullbackFunctor_map_injective b t hs h⟩

include hS in
/-- **Extension of finite étale covers.** A finite étale cover of `X` on whose geometric fibre
at `t` the kernel of `π₁(X, t) → π₁(S, t ≫ b)` acts trivially is, up to isomorphism, the
pullback along `b` of a finite étale cover of `S`. -/
theorem exists_pullback_iso_of_ker_smul_eq (Y : Cover X)
    (hY : ∀ τ : FundamentalGroup t ht, fundamentalGroupMap b t (t ≫ b) rfl ht hs τ = 1 →
      ∀ y : Fiber t Y, τ • y = y) :
    ∃ 𝒴 : Cover S, Nonempty ((pullbackFunctor b).obj 𝒴 ≅ Y) := by
  have : IrreducibleSpace X := irreducibleSpace_of_isOpenImmersion_of_point b t
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion b
  have hα := fundamentalGroupMap_surjective_of_isOpenImmersion hS b t ht hs
  let α := fundamentalGroupMap b t (t ≫ b) rfl ht hs
  let V : FintypeCat.{u} := (fiberFunctor t ht).obj Y
  let : MulAction (FundamentalGroup (t ≫ b) hs) V := descendedMulAction α hα (Y := V) hY
  let A : Action FintypeCat.{u} (FundamentalGroup (t ≫ b) hs) :=
    Action.FintypeCat.ofMulAction (FundamentalGroup (t ≫ b) hs) V
  have hA : (Action.isContinuous FintypeCat.{u} (FundamentalGroup (t ≫ b) hs)) A :=
    descendedMulAction_continuousSMul α hα
      (continuous_fundamentalGroupMap b t (t ≫ b) rfl ht hs) (Y := V) hY
  let : (continuousActionFunctor (t ≫ b) hs).IsEquivalence :=
    geometricContinuousActionEquivalence (t ≫ b) hs
  let Φ := continuousActionFunctor (t ≫ b) hs
  let i := Φ.objObjPreimageIso ⟨A, hA⟩
  let 𝒴 := Φ.objPreimage ⟨A, hA⟩
  let ψ : Fiber (t ≫ b) 𝒴 ≃ V :=
    FintypeCat.equivEquivIso.symm ((ObjectProperty.ι _ ⋙ Action.forget _ _).mapIso i)
  have hψ : ∀ (σ : FundamentalGroup (t ≫ b) hs) (z : Fiber (t ≫ b) 𝒴),
      ψ (σ • z) = σ • ψ z := fun σ z =>
    ConcreteCategory.congr_hom (i.hom.hom.comm σ) z
  refine ⟨𝒴, nonempty_iso_of_fiber_equiv t ht
    ((pullbackFiberEquiv b t (t ≫ b) rfl 𝒴).symm.trans ψ) ?_⟩
  intro τ z
  obtain ⟨w, rfl⟩ := (pullbackFiberEquiv b t (t ≫ b) rfl 𝒴).surjective z
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    ← pullbackFiberEquiv_smul b t (t ≫ b) rfl ht hs τ 𝒴, Equiv.symm_apply_apply]
  exact (hψ (α τ) w).trans (descendedMulAction_smul α hα (Y := V) hY τ (ψ w))

end OpenImmersion

end Langlands.AlgebraicGeometry.FiniteEtale
