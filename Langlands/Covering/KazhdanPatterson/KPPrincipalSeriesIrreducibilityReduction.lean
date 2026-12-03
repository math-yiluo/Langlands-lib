import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityInputStatements
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.CommutatorTwistModel
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # The root-character irreducibility criterion from its three inputs -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u uV uW

section Filtration

variable {k G : Type*} [Field k] [Monoid G]

/-- The image of an invariant submodule under an intertwiner is invariant. -/
theorem map_toSubmodule_le_comap {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {ρ : Representation k G V} {π : Representation k G W}
    (p : ρ.IntertwiningMap π) (S : Subrepresentation ρ) (g : G) :
    S.toSubmodule.map p.toLinearMap ≤ (S.toSubmodule.map p.toLinearMap).comap (π g) := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨ρ g v, S.apply_mem_toSubmodule g hv,
    Representation.IntertwiningMap.isIntertwining _ _ p g v⟩

/-- A surjective intertwiner from a finitely filtered representation onto a nonzero
representation `π` induces, for some graded piece, a surjective intertwiner from that piece onto
a nonzero quotient of `π`: take the first step of the filtration whose image is everything,
and divide by the image of the step before it. -/
theorem ObjectRepFiltration.exists_surjective_graded_quotient {A : Rep.{uV} k G} {m : ℕ}
    (s : ObjectRepFiltration A m) {W : Type uW} [AddCommGroup W] [Module k W]
    {π : Representation k G W} (p : A.ρ.IntertwiningMap π) (hp : Function.Surjective p)
    [Nontrivial W] :
    ∃ (i : Fin m) (S : Submodule k W) (hS : ∀ g, S ≤ S.comap (π g)), S ≠ ⊤ ∧
      ∃ h : (s.gradedRepresentation i).ρ.IntertwiningMap (π.quotient S hS),
        Function.Surjective h := by
  classical
  let img : Fin (m + 1) → Submodule k W := fun j =>
    (s.subrepresentation j).toSubmodule.map p.toLinearMap
  have himg : ∀ j g, img j ≤ (img j).comap (π g) := fun j g =>
    map_toSubmodule_le_comap p (s.subrepresentation j) g
  have hlast : img (Fin.last m) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, rfl⟩ := hp w
    refine ⟨v, ?_, rfl⟩
    rw [s.subrepresentation_last]
    exact Submodule.mem_top
  have hzero : img 0 ≠ ⊤ := by
    intro h
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hmem : w ∈ img 0 := h ▸ Submodule.mem_top
    obtain ⟨v, hv, rfl⟩ := hmem
    rw [s.subrepresentation_zero] at hv
    have hv0 : v = 0 := (Submodule.mem_bot k).mp hv
    exact hw (by rw [hv0, map_zero])
  have hex : ∃ j : ℕ, ∃ hj : j < m + 1, img ⟨j, hj⟩ = ⊤ := ⟨m, Nat.lt_succ_self m, hlast⟩
  obtain ⟨hj₀, hj₀top⟩ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    apply hzero
    have h0' : (⟨Nat.find hex, hj₀⟩ : Fin (m + 1)) = 0 := Fin.ext h0
    rw [← h0']
    exact hj₀top
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have him : i < m := by omega
  let iF : Fin m := ⟨i, him⟩
  have hsucc : img iF.succ = ⊤ := by
    have h : iF.succ = ⟨Nat.find hex, hj₀⟩ := Fin.ext (by rw [Fin.val_succ]; exact hi.symm)
    rw [h]
    exact hj₀top
  have hcast : img iF.castSucc ≠ ⊤ := by
    intro h
    have hlt : i < Nat.find hex := by omega
    exact Nat.find_min hex hlt ⟨by omega, h⟩
  refine ⟨iF, img iF.castSucc, himg iF.castSucc, hcast, ?_⟩
  let Fs := s.subrepresentation iF.succ
  let Fc := s.subrepresentation iF.castSucc
  let N : Submodule k Fs.toSubmodule := Fc.toSubmodule.comap Fs.toSubmodule.subtype
  let f : Fs.toSubmodule →ₗ[k] W := p.toLinearMap ∘ₗ Fs.toSubmodule.subtype
  have hN : N ≤ (img iF.castSucc).comap f := fun v hv => ⟨v, hv, rfl⟩
  let L : (Fs.toSubmodule ⧸ N) →ₗ[k] (W ⧸ img iF.castSucc) :=
    Submodule.mapQ N (img iF.castSucc) f hN
  refine ⟨⟨L, fun g => ?_⟩, ?_⟩
  · apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro v
    let v' : Fs.toSubmodule := v
    change Submodule.Quotient.mk (p (A.ρ g (v' : A))) =
      (Submodule.Quotient.mk (π g (p (v' : A))) : W ⧸ img iF.castSucc)
    rw [Representation.IntertwiningMap.isIntertwining _ _ p g]
  · intro x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hw : w ∈ img iF.succ := hsucc ▸ Submodule.mem_top
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨Submodule.Quotient.mk ⟨v, hv⟩, rfl⟩

end Filtration

section SmoothIso

variable {R G : Type*} [CommRing R] [Group G] [TopologicalSpace G]

/-- The inverse of an isomorphism of smooth representations is injective. -/
theorem SmoothRep.hom_inv_injective {A B : SmoothRep.{_, _, uV} R G} (e : A ≅ B) :
    Function.Injective (SmoothRep.hom e.inv) := by
  intro x y hxy
  have h : ∀ z, SmoothRep.hom e.hom (SmoothRep.hom e.inv z) = z := fun z => by
    rw [← Representation.IntertwiningMap.comp_apply, ← SmoothRep.hom_comp, e.inv_hom_id,
      SmoothRep.hom_id]
    rfl
  have := congrArg (SmoothRep.hom e.hom) hxy
  rwa [h, h] at this

/-- The inverse of an isomorphism of smooth representations is surjective. -/
theorem SmoothRep.hom_inv_surjective {A B : SmoothRep.{_, _, uV} R G} (e : A ≅ B) :
    Function.Surjective (SmoothRep.hom e.inv) := by
  intro x
  refine ⟨SmoothRep.hom e.hom x, ?_⟩
  rw [← Representation.IntertwiningMap.comp_apply, ← SmoothRep.hom_comp, e.hom_inv_id,
    SmoothRep.hom_id]
  rfl

end SmoothIso

section Continuity

/-- A complex character with open kernel is continuous. -/
theorem continuous_of_isOpen_ker_units {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : G →* ℂˣ) (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  have h : (fun _ : G => (1 : ℂˣ)) =ᶠ[nhds 1] f :=
    Filter.mem_of_superset (hf.mem_nhds f.ker.one_mem)
      (fun x hx => (MonoidHom.mem_ker.mp hx).symm)
  exact continuousAt_const.congr h

/-- A character of an open subgroup `Z` with open kernel extends to a character with open
kernel of any commutative subgroup `Ω` containing `Z`, because `ℂˣ` is divisible. -/
theorem exists_extension_isOpen_ker {N : Type*} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] {Z Ω : Subgroup N} (hZΩ : Z ≤ Ω) (hΩ : IsMulCommutative Ω)
    (hZ : IsOpen (Z : Set N)) (χ : Z →* ℂˣ) (hχ : IsOpen (χ.ker : Set Z)) :
    ∃ ω : Ω →* ℂˣ, Continuous ω ∧ ω.comp (Subgroup.inclusion hZΩ) = χ := by
  let e := Subgroup.subgroupOfEquivOfLe hZΩ
  let c : Z.subgroupOf Ω →* ℂˣ := χ.comp e.toMonoidHom
  have hcomm : ∀ g h : Ω, g * h * g⁻¹ * h⁻¹ ∈ (⊥ : Subgroup Ω) := by
    intro g h
    rw [Subgroup.mem_bot, hΩ.is_comm.comm g h]
    group
  obtain ⟨ω, hω, -⟩ := CommutatorTwistModel.exists_extend_character (⊥ : Subgroup Ω)
    (Z.subgroupOf Ω) hcomm c (fun x hx => by
      have hx1 : (x : Ω) = 1 := Subgroup.mem_bot.mp hx
      have : x = 1 := Subtype.ext hx1
      rw [this, map_one])
  have hres : ω.comp (Subgroup.inclusion hZΩ) = χ := by
    refine MonoidHom.ext fun z => ?_
    have h := hω (e.symm z)
    change ω (Subgroup.inclusion hZΩ z) = χ z
    have hz : ((e.symm z : Z.subgroupOf Ω) : Ω) = Subgroup.inclusion hZΩ z := by
      apply Subtype.ext
      rfl
    rw [← hz, h]
    change χ (e (e.symm z)) = χ z
    rw [e.apply_symm_apply]
  refine ⟨ω, continuous_of_isOpen_ker_units ω ?_, hres⟩
  refine Subgroup.isOpen_of_mem_nhds ω.ker (g := 1) ?_
  let O : Set Ω := (fun x : Ω => (x : N)) ⁻¹' ((fun z : Z => (z : N)) '' (χ.ker : Set Z))
  have hO : IsOpen O :=
    (hZ.isOpenMap_subtype_val _ hχ).preimage continuous_subtype_val
  have h1 : (1 : Ω) ∈ O := ⟨1, χ.ker.one_mem, rfl⟩
  refine Filter.mem_of_superset (hO.mem_nhds h1) ?_
  rintro x ⟨z, hz, hzx⟩
  have hx : x = Subgroup.inclusion hZΩ z := Subtype.ext hzx.symm
  rw [SetLike.mem_coe, MonoidHom.mem_ker, hx]
  change (ω.comp (Subgroup.inclusion hZΩ)) z = 1
  rw [hres]
  exact hz

end Continuity

namespace BorelCoverDatum

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {E : Type u} [Group E] [TopologicalSpace E]
  [LocallyCompactSpace E] [T2Space E] [NonarchimedeanGroup E]
  (X : BorelCoverDatum F r n E) [SigmaCompactSpace E]
  [CompactSpace (Induction.LeftQuotient X.P)]
  {m : ℕ} (s : Geometric.OrderedDoubleCosets X.P X.P m) (e : Fin m → Equiv.Perm (Fin r))
  (hs : ∀ i, X.q (s.representative i) = permutation r F (e i))

/-- Let `τ₁` be an irreducible smooth representation of `M`. If a smooth representation `Q` of
`E` is a quotient of `i_P(τ₁)` with nonzero normalized Jacquet module, then for some double
coset representative `x_i` there is a nonzero intertwiner from the Jacquet module of `Q` to
`τ₁ ∘ Ad(x_i⁻¹)`. -/
theorem exists_ne_zero_jacquet_graded (τ₁ : SmoothRep.{0, u, u} ℂ X.M)
    (hτ₁ : τ₁.representation.IsIrreducible) (Q : SmoothRep.{0, u, u} ℂ E)
    (f : (Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U).obj τ₁ ⟶
      Q) (hf : Function.Surjective (SmoothRep.hom f))
    [Nontrivial ((Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U).obj Q)] :
    ∃ (i : Fin m) (ψ : ((Aubert.General.jacquetFunctor.{u, u} X.decomposition
        X.isClosed_U).obj Q).representation.IntertwiningMap
        (τ₁.representation.comp (X.leviConj (s.representative i) (e i) (hs i)))), ψ ≠ 0 := by
  let J := Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U
  let I := Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U
  let p : ((I ⋙ J ⋙ SmoothRep.toRep).obj τ₁).ρ.IntertwiningMap (J.obj Q).representation :=
    SmoothRep.hom (J.map f)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨q, rfl⟩ := Jacquet.Localization.mk_surjective Q.representation X.U 1 y
    obtain ⟨x, rfl⟩ := hf q
    exact ⟨Jacquet.Localization.mk _ X.U 1 x, rfl⟩
  obtain ⟨i, S, hS, hSne, h, hh⟩ :=
    ObjectRepFiltration.exists_surjective_graded_quotient (X.jacquetObjectFiltration s τ₁) p hp
  let c := X.leviConj (s.representative i) (e i) (hs i)
  have hirr : Representation.IsIrreducible (τ₁.representation.comp c) :=
    CuspidalSupport.isIrreducible_comp_of_surjective τ₁.representation (hρ := hτ₁) c
      (X.leviConj_surjective _ _ _)
  have : (Rep.of (τ₁.representation.comp c)).ρ.IsIrreducible := hirr
  let eg := Representation.equivOfIso (X.jacquetGradedIso s i (e i) (hs i) τ₁)
  let h' := h.comp eg.symm.toIntertwiningMap
  have hh' : Function.Surjective h' := hh.comp eg.symm.surjective
  have : Nontrivial (_ ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hSne
  have hinj : Function.Injective h' := by
    rcases Representation.IsIrreducible.injective_or_eq_zero h' with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ S)
      obtain ⟨x, rfl⟩ := hh' y
      exact hy (by rw [h1]; rfl)
  let e' := h'.ofBijective ⟨hinj, hh'⟩
  let mkQ : (J.obj Q).representation.IntertwiningMap ((J.obj Q).representation.quotient S hS) :=
    ⟨S.mkQ, fun g => rfl⟩
  refine ⟨i, e'.symm.toIntertwiningMap.comp mkQ, fun h0 => ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ S)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S y
  have hx := congrArg (fun φ => φ x) h0
  change e'.symm (S.mkQ x) = 0 at hx
  apply hy
  rw [← e'.apply_symm_apply (S.mkQ x), hx, map_zero]

end BorelCoverDatum

set_option maxHeartbeats 1000000 in
/-- Kazhdan–Patterson, Corollary I.2.8, from the Weyl-translate isomorphisms, the
one-dimensionality of the endomorphisms and the Jacquet-module detection of nonzero quotients
of the genuine principal series. -/
theorem kpPrincipalSeriesIrreducibility_of_inputs
    (hWeyl : KPPrincipalSeriesWeylTranslateStatement.{u})
    (hEnd : KPPrincipalSeriesEndomorphismStatement.{u})
    (hJac : KPPrincipalSeriesQuotientJacquetStatement.{u}) :
    KPPrincipalSeriesIrreducibilityStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr hA σ hσ D ε Ω hΩ ω'
  dsimp only
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  intro hcont hω hroot
  let hΩι := fun a => hΩ.center_le
    (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
  let ω := ω'.comp (Subgroup.inclusion hΩ.center_le)
  let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
  let X := kpBorelCoverDatum σ D hn
  let : CompactSpace (Induction.LeftQuotient X.P) :=
    kpParabolic_compactSpace σ D hn (BlockShape.singletons r)
  let V := kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω
  let τ₁ : SmoothRep.{0, u, u} ℂ X.M := (genuineTorusInduction σ D ε Ω hΩι ω' hω).obj
  let I := Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U
  let J := Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U
  have hδ := kpBorelRadical_isUnimodularModulus σ D hn
  let e₁ : V.obj ≅ I.obj τ₁ :=
    (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso X.decomposition rfl hδ τ₁
  obtain ⟨m, s, e, hs⟩ := exists_kpBorelOrderedDoubleCosets σ D hn
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLag := isLagrangian_of_isMaximalCommutative σ hΩ
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  have hθ₁ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι ω' hω
    (hN.le_of_isLagrangian hLag)
  have hirr : τ₁.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLag ω' hθ₁ hcont
  -- Endomorphisms of the principal series are scalars.
  have hrank : Module.rank ℂ (V.obj ⟶ V.obj) = 1 :=
    hEnd F r n hζ hn H hH c hc ψ hψ hr D ε Ω hΩ ω' hcont hω hroot
  have hrank' :
      Module.rank ℂ (V.obj.representation.IntertwiningMap V.obj.representation) = 1 := by
    rw [← (Aubert.General.homIntertwiningEquiv V.obj V.obj).rank_eq]
    exact hrank
  have hVnt : Nontrivial V.obj := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    have : Subsingleton (V.obj.representation.IntertwiningMap V.obj.representation) :=
      ⟨fun φ₁ φ₂ => Representation.IntertwiningMap.ext
        (LinearMap.ext fun v => Subsingleton.elim _ _)⟩
    rw [rank_subsingleton'] at hrank'
    exact zero_ne_one hrank'
  have hid : Representation.IntertwiningMap.id V.obj.representation ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
    exact hv (congrArg (fun φ => φ v) h0)
  have hscalar : ∀ φ : V.obj.representation.IntertwiningMap V.obj.representation,
      ∃ a : ℂ, ∀ v, φ v = a • v := by
    intro φ
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hid).mp
      (Module.finrank_eq_of_rank_eq hrank') φ
    exact ⟨a, fun v => by rw [← ha]; rfl⟩
  -- The centre of the covered torus is open.
  have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) := by
    have : (Subgroup.center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    refine (Subgroup.center M).isOpen_of_isClosed_of_finiteIndex ?_
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hΩker : IsOpen (ω'.ker : Set Ω) := isOpen_ker_of_continuous_complex_character ω' hcont
  -- Every proper subrepresentation is killed by a nonzero endomorphism.
  have hkey : ∀ W : Subrepresentation V.obj.representation, W ≠ ⊤ →
      ∃ φ : V.obj ⟶ V.obj, SmoothRep.hom φ ≠ 0 ∧
        ∀ w ∈ W.toSubmodule, SmoothRep.hom φ w = 0 := by
    intro W hW
    let Q := SmoothRep.quotient V.obj W
    have hQgen : genuineSmoothProperty (NormalizedTwoCocycle.Extension.inl σ) ε Q := by
      intro a q
      obtain ⟨v, rfl⟩ := SmoothRep.mkQ_surjective V.obj W q
      change Submodule.Quotient.mk
          (V.obj.representation (NormalizedTwoCocycle.Extension.inl σ a) v) =
        (ε.val a : ℂ) • (Submodule.Quotient.mk v : V.obj ⧸ W.toSubmodule)
      rw [V.property a v, Submodule.Quotient.mk_smul]
    let Qg : KPGenuineSmoothRep.{u, u} σ D.topology ε := ⟨Q, hQgen⟩
    let pg : V ⟶ Qg := ObjectProperty.homMk (SmoothRep.mkQ V.obj W)
    have hpg : Function.Surjective (SmoothRep.hom pg.hom) := SmoothRep.mkQ_surjective V.obj W
    have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr
      (fun h => hW (Subrepresentation.toSubmodule_injective h))
    have hJQ : Nontrivial (J.obj Q) := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      have hQs : Subsingleton Qg.obj :=
        hJac F r n σ D hn ε Ω hΩ ω' hcont hω Qg pg hpg hsub
      exact not_subsingleton Q hQs
    let f : I.obj τ₁ ⟶ Q := e₁.inv ≫ SmoothRep.mkQ V.obj W
    have hf : Function.Surjective (SmoothRep.hom f) := by
      rw [SmoothRep.hom_comp]
      exact (SmoothRep.mkQ_surjective V.obj W).comp (SmoothRep.hom_inv_surjective e₁)
    obtain ⟨i, ψ₁, hψ₁⟩ := X.exists_ne_zero_jacquet_graded s e hs τ₁ hirr Q f hf
    let cj := X.leviConj (s.representative i) (e i) (hs i)
    let χ := kpWeylTwist σ (hs i) ω
    let conjMap : Subgroup.center M → Ω := fun z =>
      Subgroup.inclusion hΩ.center_le (Subgroup.centerCongr (torusPermutationConj σ (hs i)) z)
    have hconj : Continuous conjMap := by
      refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
      change Continuous (fun z : Subgroup.center M =>
        (s.representative i)⁻¹ * ((z : M) : σ.Extension) * s.representative i)
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const
    have hχker : IsOpen (χ.ker : Set (Subgroup.center M)) := hΩker.preimage hconj
    obtain ⟨ω₂', hc₂, hres⟩ :=
      exists_extension_isOpen_ker hΩ.center_le hΩ.isMulCommutative hZopen χ hχker
    have hω₂ : ∀ a, ω₂' ⟨_, hΩι a⟩ = ε.val a := by
      intro a
      let za : Subgroup.center M :=
        ⟨_, leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩
      have h1 : ω₂' ⟨_, hΩι a⟩ = χ za := DFunLike.congr_fun hres za
      rw [h1, ← hω a]
      change ω' (conjMap za) = ω' ⟨_, hΩι a⟩
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      change (s.representative i)⁻¹ * (NormalizedTwoCocycle.Extension.inl σ a) *
        s.representative i = NormalizedTwoCocycle.Extension.inl σ a
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp (σ.inl_mem_center a) (s.representative i),
        inv_mul_cancel_left]
    let ω₂ := ω₂'.comp (Subgroup.inclusion hΩ.center_le)
    have hi : χ = ω₂ := hres.symm
    let τ₂ : SmoothRep.{0, u, u} ℂ X.M := (genuineTorusInduction σ D ε Ω hΩι ω₂' hω₂).obj
    have hθ₂ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε hΩι ω₂' hω₂
      (hN.le_of_isLagrangian hLag)
    have hgr (z : Subgroup.center X.M) (v : τ₁) :
        τ₁.representation (cj z) v = (χ z : ℂ) • v := by
      let z' := Subgroup.centerCongr (torusPermutationConj σ (hs i)) z
      exact smoothInduced_lagrangian_apply_of_mem_center hLag ω' z'.property v
    have hπi : Representation.IsIrreducible (τ₁.representation.comp cj) :=
      CuspidalSupport.isIrreducible_comp_of_surjective τ₁.representation (hρ := hirr) cj
        (X.leviConj_surjective _ _ _)
    have hrank₂ : Module.rank ℂ (Representation.IntertwiningMap
        (τ₁.representation.comp cj) τ₂.representation) = 1 :=
      rank_intertwiningMap_smoothInduced hN hLag ω₂' hθ₂ hc₂ (τ₁.representation.comp cj) hπi
        fun z hz v => by
          change τ₁.representation (cj z) v = (ω₂ ⟨z, hz⟩ : ℂ) • v
          rw [← hi]
          exact hgr ⟨z, hz⟩ v
    have : Nontrivial (Representation.IntertwiningMap
        (τ₁.representation.comp cj) τ₂.representation) :=
      rank_pos_iff_nontrivial.mp (by rw [hrank₂]; exact one_pos)
    obtain ⟨η, hη⟩ := exists_ne (0 : Representation.IntertwiningMap
      (τ₁.representation.comp cj) τ₂.representation)
    have hηinj : Function.Injective η :=
      (Representation.IsIrreducible.injective_or_eq_zero η).resolve_right hη
    let ψ₂ := η.comp ψ₁
    have hψ₂ : ψ₂ ≠ 0 := by
      intro h0
      apply hψ₁
      refine Representation.IntertwiningMap.ext (LinearMap.ext fun y => ?_)
      apply hηinj
      have hy := congrArg (fun φ => φ y) h0
      change η (ψ₁ y) = 0 at hy
      change η (ψ₁ y) = η 0
      rw [hy, map_zero]
    let Fr := Aubert.General.normalizedFrobeniusEquiv X.decomposition X.isClosed_U hδ Q τ₂
    let Φ : Q ⟶ I.obj τ₂ := Fr.symm (SmoothRep.ofHom ψ₂)
    have hΦ : SmoothRep.hom Φ ≠ 0 := by
      intro h0
      have h1 : Φ = 0 :=
        (Aubert.General.homIntertwiningEquiv Q (I.obj τ₂)).injective (by rw [map_zero]; exact h0)
      have h2 : SmoothRep.ofHom ψ₂ = (0 : J.obj Q ⟶ τ₂) := by
        have h3 := congrArg Fr h1
        rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
      apply hψ₂
      have h4 := congrArg (Aubert.General.homIntertwiningEquiv (J.obj Q) τ₂) h2
      rw [map_zero] at h4
      exact h4
    let V₂ := kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω₂' hω₂
    let e₂ : V₂.obj ≅ I.obj τ₂ :=
      (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso X.decomposition rfl hδ τ₂
    obtain ⟨eA⟩ := hWeyl F r n hζ hn H hH c hc ψ hψ hr D ε Ω hΩ ω' ω₂' hcont hc₂ hω hω₂ hroot
      (e i) (s.representative i) (hs i) hi
    let φ : V.obj ⟶ V.obj := SmoothRep.mkQ V.obj W ≫ Φ ≫ e₂.inv ≫ eA.inv
    obtain ⟨q, hq⟩ : ∃ q, SmoothRep.hom Φ q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hΦ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
    obtain ⟨v, rfl⟩ := SmoothRep.mkQ_surjective V.obj W q
    refine ⟨φ, fun h0 => ?_, fun w hw => ?_⟩
    · have hv := congrArg (fun φ' => φ' v) h0
      change SmoothRep.hom eA.inv (SmoothRep.hom e₂.inv
        (SmoothRep.hom Φ (SmoothRep.hom (SmoothRep.mkQ V.obj W) v))) = 0 at hv
      apply hq
      apply SmoothRep.hom_inv_injective e₂
      apply SmoothRep.hom_inv_injective eA
      rw [hv, map_zero, map_zero]
    · change SmoothRep.hom eA.inv (SmoothRep.hom e₂.inv
        (SmoothRep.hom Φ (Submodule.Quotient.mk w))) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hw]
      exact (congrArg (SmoothRep.hom eA.inv)
        ((congrArg (SmoothRep.hom e₂.inv) (map_zero (SmoothRep.hom Φ))).trans
          (map_zero _))).trans (map_zero _)
  -- Conclusion.
  have hbt : (⊥ : Subrepresentation V.obj.representation) ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
    have hmem : v ∈ (⊤ : Subrepresentation V.obj.representation).toSubmodule := Submodule.mem_top
    rw [← h] at hmem
    exact hv ((Submodule.mem_bot ℂ).mp hmem)
  show IsSimpleOrder (Subrepresentation V.obj.representation)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun W => ?_ }
  by_cases hW : W = ⊤
  · exact Or.inr hW
  left
  obtain ⟨φ, hφ, hφW⟩ := hkey W hW
  obtain ⟨a, ha⟩ := hscalar (SmoothRep.hom φ)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hφ
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change SmoothRep.hom φ v = 0
    rw [ha, zero_smul]
  apply Subrepresentation.toSubmodule_injective
  show W.toSubmodule = ⊥
  rw [eq_bot_iff]
  intro w hw
  have h0 := hφW w hw
  rw [ha] at h0
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h0).resolve_left ha0)

end Langlands.KazhdanPatterson
