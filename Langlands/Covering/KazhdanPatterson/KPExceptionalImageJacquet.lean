import Langlands.Covering.KazhdanPatterson.KPExceptionalImageKernels
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesInterpolation
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesQuotientJacquetProof
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.KPReducibilityExponentDuality
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityReduction
import Langlands.Representation.Jacquet.LocalizationExactnessProof
import Langlands.Representation.Category.SmoothCoproducts
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Borel Jacquet modules of the exceptional image -/

noncomputable section

open CategoryTheory MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversions permutationInversionCount)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open ClosedSemidirect (trivialRadicalCharacter)
open Langlands.Classification (IsIrreducibleHead IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] (T : ClosedSemidirect.Triple G)

/-- Normalized radical coinvariants preserve surjections. -/
theorem trivialRadical_map_surjective {A B : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ B)
    (hf : Function.Surjective (SmoothRep.hom f)) :
    Function.Surjective
      (SmoothRep.hom ((trivialRadicalCharacter T).normalizedLocalizationFunctor.map f)) :=
  Jacquet.Localization.map_surjective T.U (trivialRadicalCharacter T).theta T.M T.normalizes
    (trivialRadicalCharacter T).invariant (SmoothRep.hom f) hf

/-- Normalized radical coinvariants preserve injections when the radical is a limit of compact
subgroups. -/
theorem trivialRadical_map_injective (hU : Jacquet.Localization.IsLimitOfCompactSubgroups T.U)
    {A B : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ B) (hf : Function.Injective (SmoothRep.hom f)) :
    Function.Injective
      (SmoothRep.hom ((trivialRadicalCharacter T).normalizedLocalizationFunctor.map f)) :=
  Jacquet.Localization.map_injective_of_smooth T.U hU (trivialRadicalCharacter T).theta
    (IsLocallyConstant.of_constant _ fun _ _ => rfl) T.M T.normalizes
    (trivialRadicalCharacter T).invariant (SmoothRep.hom f) hf B.isSmooth

/-- Normalized radical coinvariants are exact in the middle. -/
theorem trivialRadical_map_range_eq_ker {A B C : SmoothRep.{0, u, u} ℂ G} (f : A ⟶ B)
    (g : B ⟶ C) (hg : Function.Surjective (SmoothRep.hom g))
    (hex : LinearMap.range (SmoothRep.hom f).toLinearMap =
      LinearMap.ker (SmoothRep.hom g).toLinearMap) :
    LinearMap.range
        (SmoothRep.hom ((trivialRadicalCharacter T).normalizedLocalizationFunctor.map f)).toLinearMap =
      LinearMap.ker
        (SmoothRep.hom ((trivialRadicalCharacter T).normalizedLocalizationFunctor.map g)).toLinearMap :=
  Jacquet.Localization.map_range_eq_ker T.U (trivialRadicalCharacter T).theta T.M T.normalizes
    (trivialRadicalCharacter T).invariant (SmoothRep.hom f) (SmoothRep.hom g) hg hex

end Generic

section DirectSum

variable {M : Type u} [Group M] [TopologicalSpace M] {ι : Type} [DecidableEq ι]

/-- In a direct sum of representations on which the centre acts by pairwise distinct
characters, a vector on which the centre acts by the character of one summand lies in that
summand. -/
theorem eq_directSumι_of_central (τ : ι → SmoothRep.{0, u, u} ℂ M)
    (χ : ι → Subgroup.center M →* ℂˣ) (hχ : Function.Injective χ)
    (hτ : ∀ i (z : Subgroup.center M) (v : τ i), (τ i).representation z v = (χ i z : ℂ) • v)
    (i₀ : ι) (x : SmoothRep.directSum τ)
    (hx : ∀ z : Subgroup.center M,
      (SmoothRep.directSum τ).representation z x = (χ i₀ z : ℂ) • x) :
    x = SmoothRep.hom (SmoothRep.directSumι τ i₀)
      (SmoothRep.hom (SmoothRep.directSumπ τ i₀) x) := by
  classical
  let y : DirectSum ι (fun i => τ i) := x
  have hy : ∀ z : Subgroup.center M,
      DirectSum.lmap (fun i => (τ i).representation z) y = (χ i₀ z : ℂ) • y := hx
  change y = DirectSum.lof ℂ ι (fun i => (τ i : Type u)) i₀
    (DirectSum.component ℂ ι (fun i => (τ i : Type u)) i₀ y)
  apply DirectSum.ext
  intro j
  by_cases hj : j = i₀
  · subst hj
    rw [DirectSum.lof_apply]
    rfl
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
    have hne : χ j ≠ χ i₀ := fun h => hj (hχ h)
    obtain ⟨z, hz⟩ : ∃ z, χ j z ≠ χ i₀ z := by
      by_contra hcon
      push Not at hcon
      exact hne (MonoidHom.ext hcon)
    have h := congrArg (fun w : DirectSum ι (fun i => τ i) => w j) (hy z)
    simp only [DirectSum.lmap_apply, DirectSum.smul_apply] at h
    rw [hτ] at h
    have h' : ((χ j z : ℂ) - (χ i₀ z : ℂ)) • y j = 0 := by
      rw [sub_smul, h, sub_self]
    refine (smul_eq_zero.mp h').resolve_left ?_
    exact sub_ne_zero.mpr fun h'' => hz (Units.ext h'')

end DirectSum

section Helpers

variable {M : Type u} [Group M] [TopologicalSpace M]

private theorem iso_inv_hom_apply {A B : SmoothRep.{0, u, u} ℂ M} (e : A ≅ B) (x : A) :
    SmoothRep.hom e.inv (SmoothRep.hom e.hom x) = x := by
  change SmoothRep.hom (e.hom ≫ e.inv) x = x
  rw [e.hom_inv_id]
  rfl

private theorem iso_hom_inv_apply {A B : SmoothRep.{0, u, u} ℂ M} (e : A ≅ B) (y : B) :
    SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y :=
  iso_inv_hom_apply e.symm y

/-- A morphism of smooth representations vanishes exactly when its underlying map does. -/
theorem smoothRep_eq_zero_iff {A B : SmoothRep.{0, u, u} ℂ M} (f : A ⟶ B) :
    f = 0 ↔ ∀ x, SmoothRep.hom f x = 0 := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    have h' : SmoothRep.hom f = SmoothRep.hom (0 : A ⟶ B) :=
      Representation.IntertwiningMap.ext (LinearMap.ext h)
    rw [← SmoothRep.ofHom_hom f, h', SmoothRep.ofHom_hom]

/-- A scalar action of a group element transfers along isomorphisms. -/
theorem apply_eq_smul_of_iso {A B : SmoothRep.{0, u, u} ℂ M} (e : A ≅ B) {g : M} {c : ℂ}
    (hB : ∀ b : B, B.representation g b = c • b) (a : A) : A.representation g a = c • a := by
  have h := (SmoothRep.hom e.inv).isIntertwining _ _ g (SmoothRep.hom e.hom a)
  rw [iso_inv_hom_apply] at h
  rw [← h, hB, map_smul, iso_inv_hom_apply]

/-- Irreducibility transfers along isomorphisms of smooth representations. -/
theorem isIrreducible_of_iso {A B : SmoothRep.{0, u, u} ℂ M} (e : A ≅ B)
    (hB : B.representation.IsIrreducible) : A.representation.IsIrreducible := by
  let e' := SmoothRep.equivOfIso e
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hB ⊢
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e'.toIntertwiningMap)
    e'.bijective).mpr hB

omit [TopologicalSpace M] in
/-- An irreducible representation has a nonzero vector. -/
theorem nontrivial_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} (h : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  ext v
  exact ⟨fun _ => trivial, fun _ => Subsingleton.elim v 0 ▸ (Submodule.zero_mem _)⟩

omit [TopologicalSpace M] in
/-- If an intertwiner out of an irreducible representation sends some vector to a nonzero
vector of a subrepresentation `T`, then its whole range lies in `T`. -/
theorem range_le_of_apply_mem {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {π : Representation ℂ M W} (hπ : π.IsIrreducible) {ρ : Representation ℂ M V}
    (j : π.IntertwiningMap ρ) (T : Subrepresentation ρ) {x : W} (hx : j x ∈ T) (hx0 : j x ≠ 0) :
    j.range ≤ T := by
  let C : Subrepresentation π := ⟨T.toSubmodule.comap j.toLinearMap, fun g v hv => by
    -- the preimage of `T` is invariant
    change j (π g v) ∈ T.toSubmodule
    rw [j.isIntertwining _ _ g v]
    exact T.apply_mem_toSubmodule g hv⟩
  rcases hπ.eq_bot_or_eq_top C with hC | hC
  · exfalso
    have hxC : x ∈ C := hx
    rw [hC] at hxC
    have hx' : x = 0 := (Submodule.mem_bot ℂ).mp hxC
    exact hx0 (by rw [hx', map_zero])
  · rintro y ⟨v, rfl⟩
    have hv : v ∈ C := by
      rw [hC]
      trivial
    exact hv

/-- A morphism with injective underlying map out of a nonzero representation is nonzero. -/
theorem ne_zero_of_injective {A B : SmoothRep.{0, u, u} ℂ M} (f : A ⟶ B)
    (hf : Function.Injective (SmoothRep.hom f)) [Nontrivial A] : f ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  apply hx
  apply hf
  rw [h, map_zero]
  rfl

omit [TopologicalSpace M] in
/-- A nonzero subrepresentation contains a nonzero vector. -/
theorem exists_mem_ne_zero_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} {S : Subrepresentation ρ} (hS : S ≠ ⊥) : ∃ x ∈ S, x ≠ 0 := by
  by_contra h
  push Not at h
  apply hS
  ext x
  exact ⟨fun hx => h x hx ▸ Submodule.zero_mem _, fun hx => (Submodule.mem_bot ℂ).mp hx ▸
    S.toSubmodule.zero_mem⟩

end Helpers

section DirectSumMaps

variable {M : Type u} [Group M] [TopologicalSpace M] {ι : Type} [DecidableEq ι]

/-- A nonzero morphism out of a direct sum is nonzero on some summand. -/
theorem exists_directSumι_comp_ne_zero (τ : ι → SmoothRep.{0, u, u} ℂ M)
    {J : SmoothRep.{0, u, u} ℂ M} (q : SmoothRep.directSum τ ⟶ J) (hq : q ≠ 0) :
    ∃ i, SmoothRep.directSumι τ i ≫ q ≠ 0 := by
  by_contra h
  push Not at h
  apply hq
  rw [smoothRep_eq_zero_iff]
  suffices ∀ y : DirectSum ι (fun i => (τ i : Type u)), SmoothRep.hom q y = 0 from
    fun x => this x
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact map_zero _
  | of i v => exact (smoothRep_eq_zero_iff _).mp (h i) v
  | add x y hx hy =>
    exact (map_add (SmoothRep.hom q) x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero 0))

/-- If a surjection out of a direct sum onto a nonzero representation vanishes on every
summand but one, and that summand is irreducible, then it restricts to an isomorphism on that
summand. -/
theorem nonempty_iso_of_directSumι_comp_eq_zero (τ : ι → SmoothRep.{0, u, u} ℂ M)
    {J : SmoothRep.{0, u, u} ℂ M} (q : SmoothRep.directSum τ ⟶ J)
    (hq : Function.Surjective (SmoothRep.hom q)) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → SmoothRep.directSumι τ i ≫ q = 0)
    (hirr : (τ i₀).representation.IsIrreducible) [Nontrivial J] : Nonempty (τ i₀ ≅ J) := by
  let ψ := SmoothRep.hom (SmoothRep.directSumι τ i₀ ≫ q)
  have key : ∀ y : DirectSum ι (fun i => (τ i : Type u)), ∃ t, ψ t = SmoothRep.hom q y := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, (map_zero ψ).trans (map_zero (SmoothRep.hom q)).symm⟩
    | of i v =>
      by_cases hi : i = i₀
      · subst hi
        exact ⟨v, rfl⟩
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact ((smoothRep_eq_zero_iff _).mp (h0 i hi) v).symm
    | add x y hx hy =>
      obtain ⟨t₁, ht₁⟩ := hx
      obtain ⟨t₂, ht₂⟩ := hy
      exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂]; exact (map_add (SmoothRep.hom q) x y).symm⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact key x
  have hinj : Function.Injective ψ := by
    have := hirr
    rcases Representation.IsIrreducible.injective_or_eq_zero ψ with h | h
    · exact h
    · exfalso
      obtain ⟨y, hy⟩ := exists_ne (0 : J)
      obtain ⟨t, rfl⟩ := hsurj y
      exact hy (by rw [h]; rfl)
  exact ⟨SmoothRep.mkIso (ψ.ofBijective ⟨hinj, hsurj⟩)⟩

/-- In a direct sum of representations with pairwise distinct central characters, the image
of any nonzero map from a representation with the central character of an irreducible summand
contains every vector with that central character coming from another such representation. -/
theorem exists_apply_eq_of_central (τ : ι → SmoothRep.{0, u, u} ℂ M)
    (χ : ι → Subgroup.center M →* ℂˣ) (hχ : Function.Injective χ)
    (hτ : ∀ i (z : Subgroup.center M) (v : τ i), (τ i).representation z v = (χ i z : ℂ) • v)
    (i₀ : ι) (hirr : (τ i₀).representation.IsIrreducible)
    {X A B : SmoothRep.{0, u, u} ℂ M} (φ : X ≅ SmoothRep.directSum τ) (fA : A ⟶ X)
    (fB : B ⟶ X)
    (hA : ∀ (z : Subgroup.center M) (a : A), A.representation z a = (χ i₀ z : ℂ) • a)
    (hB : ∀ (z : Subgroup.center M) (b : B), B.representation z b = (χ i₀ z : ℂ) • b)
    (hfA : fA ≠ 0) (b : B) : ∃ a, SmoothRep.hom fA a = SmoothRep.hom fB b := by
  have hcent : ∀ {C : SmoothRep.{0, u, u} ℂ M} (f : C ⟶ X)
      (_ : ∀ (z : Subgroup.center M) (c : C), C.representation z c = (χ i₀ z : ℂ) • c) (c : C),
      SmoothRep.hom (f ≫ φ.hom) c = SmoothRep.hom (SmoothRep.directSumι τ i₀)
        (SmoothRep.hom (SmoothRep.directSumπ τ i₀) (SmoothRep.hom (f ≫ φ.hom) c)) := by
    intro C f hC c
    refine eq_directSumι_of_central τ χ hχ hτ i₀ _ fun z => ?_
    rw [← (SmoothRep.hom (f ≫ φ.hom)).isIntertwining _ _ z c, hC, map_smul]
  let β := fA ≫ φ.hom ≫ SmoothRep.directSumπ τ i₀
  have hβ : SmoothRep.hom β ≠ 0 := by
    intro h0
    apply hfA
    rw [smoothRep_eq_zero_iff]
    intro a
    have h1 := hcent fA hA a
    have h2 : SmoothRep.hom β a = 0 := by rw [h0]; rfl
    have h3 : SmoothRep.hom (fA ≫ φ.hom) a = 0 := by
      rw [h1]
      change SmoothRep.hom (SmoothRep.directSumι τ i₀) (SmoothRep.hom β a) = 0
      rw [h2, map_zero]
    rw [← iso_inv_hom_apply φ (SmoothRep.hom fA a)]
    change SmoothRep.hom φ.inv (SmoothRep.hom (fA ≫ φ.hom) a) = 0
    rw [h3, map_zero]
  have hβs : Function.Surjective (SmoothRep.hom β) := by
    have := hirr
    exact (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom β)).resolve_right hβ
  obtain ⟨a, ha⟩ := hβs (SmoothRep.hom (SmoothRep.directSumπ τ i₀) (SmoothRep.hom (fB ≫ φ.hom) b))
  refine ⟨a, ?_⟩
  rw [← iso_inv_hom_apply φ (SmoothRep.hom fA a), ← iso_inv_hom_apply φ (SmoothRep.hom fB b)]
  congr 1
  change SmoothRep.hom (fA ≫ φ.hom) a = SmoothRep.hom (fB ≫ φ.hom) b
  rw [hcent fA hA a, hcent fB hB b]
  exact congrArg _ ha

end DirectSumMaps


section Basic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

include hn in
/-- The genuine torus representation of an inducing datum is irreducible (Stone–von Neumann). -/
theorem isIrreducible_torusRepresentation (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    P.torusRepresentation.obj.representation.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have hInj := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)) P.character
    P.coefficient (hN.le_of_isLagrangian hLag)
  exact isIrreducible_smoothInduced_lagrangian hN hLag P.character hInj P.continuous_character

/-- The centre of the covered torus acts on the torus representation by the central
character. -/
theorem torusRepresentation_apply_center (P : KPPrincipalSeriesCharacter σ D ε)
    (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ))
    (v : letI := D.topology; P.torusRepresentation.obj) :
    letI := D.topology
    P.torusRepresentation.obj.representation z v = (P.centralCharacter z : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  exact smoothInduced_lagrangian_apply_of_mem_center
    (isLagrangian_of_isMaximalCommutative σ P.maximal) P.character z.property v

include hn in
/-- Kazhdan–Patterson, Proposition I.2.2: at a regular central character, the homomorphisms
between two genuine principal series induced from the same maximal commutative subgroup form a
space of dimension at most one. -/
theorem rank_hom_principalSeries_le_one (P R : KPPrincipalSeriesCharacter σ D ε)
    (h : P.subgroup = R.subgroup) (hreg : IsKPRegular σ P.centralCharacter) :
    letI := D.topology
    Module.rank ℂ ((P.principalSeries hn).obj ⟶ (R.principalSeries hn).obj) ≤ 1 := by
  obtain ⟨Ω, hΩ, χ, hχ, hcoef⟩ := R
  subst h
  exact (kpPrincipalSeriesHom F r n σ D hn ε P.subgroup P.maximal P.character χ
    P.continuous_character hχ P.coefficient hcoef hreg).1

include hn in
/-- A nonzero quotient of a genuine principal series has nonzero normalized Borel Jacquet
module. This is the Library theorem `kpPrincipalSeriesQuotientJacquet`; at this step of the
proof of Theorem I.2.9, Kazhdan–Patterson cite Bernstein–Zelevinsky, §2.4. -/
theorem nontrivial_jacquet_of_surjective (P : KPPrincipalSeriesCharacter σ D ε)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (f : P.principalSeries hn ⟶ Y) :
    letI := D.topology
    Function.Surjective (SmoothRep.hom f.hom) → Nontrivial Y.obj →
      Nontrivial ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj Y).obj := by
  intro hf hY
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  exact not_subsingleton Y.obj (kpPrincipalSeriesQuotientJacquet F r n σ D hn ε P.subgroup
    P.maximal P.character P.continuous_character P.coefficient Y f hf hsub)

include hn in
/-- Kazhdan–Patterson, Proposition I.2.2: at a regular central character all nonzero
intertwiners from the principal series of `P` to that of `R` have the same kernel, since they
span a space of dimension at most one. -/
theorem ker_eq_of_ne_zero (P R : KPPrincipalSeriesCharacter σ D ε)
    (hreg : IsKPRegular σ P.centralCharacter) {A B : KPPrincipalSeriesIntertwiner hn P R}
    (hA : A ≠ 0) (hB : B ≠ 0) : A.ker = B.ker := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) := by
    have : (Subgroup.center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    refine (Subgroup.center M).isOpen_of_isClosed_of_finiteIndex ?_
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hcont : Continuous R.centralCharacter :=
    R.continuous_character.comp (continuous_inclusion R.maximal.center_le)
  obtain ⟨ω, hωc, hωres⟩ := exists_extension_isOpen_ker P.maximal.center_le
    P.maximal.isMulCommutative hZopen R.centralCharacter
    (isOpen_ker_of_continuous_complex_character _ hcont)
  have hω : ∀ a, ω ⟨_, P.maximal.center_le
      (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)⟩ = ε.val a := by
    intro a
    let za : Subgroup.center M :=
      ⟨_, leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩
    have h1 := DFunLike.congr_fun hωres za
    exact h1.trans (R.coefficient a)
  let R' : KPPrincipalSeriesCharacter σ D ε := ⟨P.subgroup, P.maximal, ω, hωc, hω⟩
  have hcc : R'.centralCharacter = R.centralCharacter := hωres
  obtain ⟨e⟩ := nonempty_principalSeries_iso hn R R' hcc.symm
  let E := SmoothRep.hom e.hom
  have hE : Function.Injective E := by
    intro x y hxy
    have h := congrArg (SmoothRep.hom e.inv) hxy
    have hinv : ∀ z, SmoothRep.hom e.inv (E z) = z := fun z => by
      change SmoothRep.hom (e.hom ≫ e.inv) z = z
      rw [e.hom_inv_id]
      rfl
    rwa [hinv, hinv] at h
  have hrank := rank_hom_principalSeries_le_one hn P R' rfl hreg
  rw [(Aubert.General.homIntertwiningEquiv _ _).rank_eq, rank_le_one_iff] at hrank
  obtain ⟨v₀, hv₀⟩ := hrank
  have hker : ∀ C : KPPrincipalSeriesIntertwiner hn P R, C ≠ 0 → C.ker = v₀.ker := by
    intro C hC
    obtain ⟨a, ha⟩ := hv₀ (E.comp C)
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hC
      refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => hE ?_)
      have := congrArg (fun T => T x) ha
      simp only [zero_smul] at this
      change E (C x) = E 0
      rw [map_zero]
      exact this.symm
    ext x
    change C x = 0 ↔ v₀ x = 0
    have hx := congrArg (fun T => T x) ha
    simp only [Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply] at hx
    constructor
    · intro h0
      rw [h0, map_zero] at hx
      exact (smul_eq_zero.mp hx).resolve_left ha0
    · intro h0
      apply hE
      rw [← hx, h0, smul_zero, map_zero]
  rw [hker A hA, hker B hB]

include hn in
/-- Kazhdan–Patterson, Lemma I.2.7 with Proposition I.2.2: if the Borel Jacquet module of an
admissible quotient `Y` of the principal series of a regular `P` contains the torus
representation of `R`, then every nonzero intertwiner from the principal series of `P` to that
of `R` kills the kernel of the quotient map: `ker q ⊆ ker I`. -/
theorem ker_le_of_isSubrepresentation_jacquet (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (P R : KPPrincipalSeriesCharacter σ D ε) (hreg : IsKPRegular σ P.centralCharacter)
    {I : KPPrincipalSeriesIntertwiner hn P R} (hI : I ≠ 0)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε) (q : P.principalSeries hn ⟶ Y)
    (hq : letI := D.topology; Function.Surjective (SmoothRep.hom q.hom))
    (hY : letI := D.topology; Y.obj.IsAdmissible)
    (hsub : letI := D.topology; R.torusRepresentation.obj.IsSubrepresentation
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj Y).obj) :
    letI := D.topology
    (SmoothRep.hom q.hom).ker ≤ I.ker := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨a, ha⟩ := (hadj F r n σ D hn ε R Y.obj hY).mp hsub
  let B : KPPrincipalSeriesIntertwiner hn P R := (SmoothRep.hom a).comp (SmoothRep.hom q.hom)
  have hB : B ≠ 0 := by
    intro hB0
    apply ha
    rw [smoothRep_eq_zero_iff]
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact congrArg (fun T => T x) hB0
  rw [ker_eq_of_ne_zero hn P R hreg hI hB]
  intro x hx
  rw [Representation.IntertwiningMap.mem_ker] at hx ⊢
  change SmoothRep.hom a (SmoothRep.hom q.hom x) = 0
  rw [hx, map_zero]

end KPPrincipalSeriesCharacter

/-- The genuine smooth representation on an invariant subspace of a genuine representation. -/
def kpGenuineSub (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    KPGenuineSmoothRep.{u, u} σ D.topology ε := by
  letI := D.topology
  exact ⟨A.obj.subrepresentation S, GenuineSmoothRep.property_of_injective (inl σ) ε
    (A.obj.subtype S) (A.obj.subtype_injective S) A.property⟩

/-- The inclusion of a genuine invariant subspace. -/
def kpGenuineSubι (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    kpGenuineSub A S ⟶ A := by
  letI := D.topology
  exact ObjectProperty.homMk (A.obj.subtype S)

theorem kpGenuineSubι_injective (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    letI := D.topology
    Function.Injective (SmoothRep.hom (kpGenuineSubι A S).hom) := by
  let _ := D.topology
  exact A.obj.subtype_injective S

theorem kpGenuineSubι_range (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    letI := D.topology
    (SmoothRep.hom (kpGenuineSubι A S).hom).range = S := by
  let _ := D.topology
  apply Subrepresentation.toSubmodule_injective
  exact Submodule.range_subtype S.toSubmodule

/-- The genuine smooth quotient of a genuine representation by an invariant subspace. -/
def kpGenuineQuot (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    KPGenuineSmoothRep.{u, u} σ D.topology ε := by
  letI := D.topology
  exact ⟨A.obj.quotient S, GenuineSmoothRep.property_of_surjective (inl σ) ε
    (A.obj.mkQ S) (A.obj.mkQ_surjective S) A.property⟩

/-- The quotient map onto a genuine quotient. -/
def kpGenuineMkQ (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    A ⟶ kpGenuineQuot A S := by
  letI := D.topology
  exact ObjectProperty.homMk (A.obj.mkQ S)

theorem kpGenuineMkQ_surjective (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    letI := D.topology
    Function.Surjective (SmoothRep.hom (kpGenuineMkQ A S).hom) := by
  let _ := D.topology
  exact A.obj.mkQ_surjective S

theorem kpGenuineMkQ_ker (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    letI := D.topology
    (SmoothRep.hom (kpGenuineMkQ A S).hom).ker = S := by
  let _ := D.topology
  apply Subrepresentation.toSubmodule_injective
  exact Submodule.ker_mkQ S.toSubmodule

theorem kpGenuine_range_eq_ker (A : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (S : letI := D.topology; Subrepresentation A.obj.representation) :
    letI := D.topology
    LinearMap.range (SmoothRep.hom (kpGenuineSubι A S).hom).toLinearMap =
      LinearMap.ker (SmoothRep.hom (kpGenuineMkQ A S).hom).toLinearMap := by
  let _ := D.topology
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype, Submodule.ker_mkQ]

/-- Admissibility passes to genuine subrepresentations. -/
theorem kpGenuine_isAdmissible_of_injective {A B : KPGenuineSmoothRep.{u, u} σ D.topology ε}
    (f : A ⟶ B) (hf : letI := D.topology; Function.Injective (SmoothRep.hom f.hom))
    (hB : letI := D.topology; B.obj.IsAdmissible) :
    letI := D.topology
    A.obj.IsAdmissible := by
  let _ := D.topology
  exact isAdmissible_of_injective (SmoothRep.hom f.hom) hf hB

/-- Admissibility passes to genuine quotients. -/
theorem kpGenuine_isAdmissible_of_surjective {A B : KPGenuineSmoothRep.{u, u} σ D.topology ε}
    (f : A ⟶ B) (hf : letI := D.topology; Function.Surjective (SmoothRep.hom f.hom))
    (hA : letI := D.topology; A.obj.IsAdmissible) :
    letI := D.topology
    B.obj.IsAdmissible := by
  let _ := D.topology
  exact Unramified.SphericalExistence.isAdmissible_of_surjective (kpCover_compactOpenCofinal σ D)
    (SmoothRep.hom f.hom) hf hA

/-- The normalized Borel Jacquet functor preserves surjections. -/
theorem kpJacquet_map_surjective {A B : KPGenuineSmoothRep.{u, u} σ D.topology ε} (f : A ⟶ B)
    (hf : letI := D.topology; Function.Surjective (SmoothRep.hom f.hom)) :
    letI := D.topology
    Function.Surjective
      (SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map f).hom) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact trivialRadical_map_surjective (kpParabolicTriple σ D hn (BlockShape.singletons r)) f.hom hf

/-- The normalized Borel Jacquet functor preserves injections. -/
theorem kpJacquet_map_injective {A B : KPGenuineSmoothRep.{u, u} σ D.topology ε} (f : A ⟶ B)
    (hf : letI := D.topology; Function.Injective (SmoothRep.hom f.hom)) :
    letI := D.topology
    Function.Injective
      (SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map f).hom) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact trivialRadical_map_injective (kpParabolicTriple σ D hn (BlockShape.singletons r))
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn _) f.hom hf

/-- The normalized Borel Jacquet functor is exact in the middle. -/
theorem kpJacquet_map_range_eq_ker {A B C : KPGenuineSmoothRep.{u, u} σ D.topology ε}
    (f : A ⟶ B) (g : B ⟶ C) (hg : letI := D.topology; Function.Surjective (SmoothRep.hom g.hom))
    (hex : letI := D.topology; LinearMap.range (SmoothRep.hom f.hom).toLinearMap =
      LinearMap.ker (SmoothRep.hom g.hom).toLinearMap) :
    letI := D.topology
    LinearMap.range (SmoothRep.hom
        ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map f).hom).toLinearMap =
      LinearMap.ker (SmoothRep.hom
        ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map g).hom).toLinearMap := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact trivialRadical_map_range_eq_ker (kpParabolicTriple σ D hn (BlockShape.singletons r))
    f.hom g.hom hg hex

/-- The corestriction of an intertwiner between principal series onto its image. -/
def kpImageCorestriction {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    P.principalSeries hn ⟶ kpGenuineSub (Q.principalSeries hn) I.range := by
  letI := D.topology
  exact ObjectProperty.homMk (SmoothRep.ofHom
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (LinearMap.codRestrict I.range.toSubmodule I.toLinearMap fun v => ⟨v, rfl⟩)
      fun g v => Subtype.ext (I.isIntertwining _ _ g v)))

theorem kpImageCorestriction_surjective {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    letI := D.topology
    Function.Surjective (SmoothRep.hom (kpImageCorestriction hn I).hom) := by
  rintro ⟨_, v, rfl⟩
  exact ⟨v, rfl⟩

theorem kpImageCorestriction_ker {P Q : KPPrincipalSeriesCharacter σ D ε}
    (I : KPPrincipalSeriesIntertwiner hn P Q) :
    letI := D.topology
    (SmoothRep.hom (kpImageCorestriction hn I).hom).ker = I.ker := by
  ext v
  exact Subtype.ext_iff

/-- The normalized Borel Jacquet functor applied to a composite. -/
theorem kpJacquet_map_comp_apply {A B C : KPGenuineSmoothRep.{u, u} σ D.topology ε}
    (f : A ⟶ B) (g : B ⟶ C)
    (x : letI := D.topology; ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj A).obj) :
    letI := D.topology
    SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map (f ≫ g)).hom x =
      SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map g).hom
        (SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map f).hom x) := by
  rw [Functor.map_comp]
  rfl

end Basic

section DetectKernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

namespace KPPrincipalSeriesCharacter

include hn in
/-- Kazhdan–Patterson, proof of Theorem I.2.9: let `P` be regular, identify the Borel Jacquet
module of its principal series with the direct sum of the Weyl-twisted torus representations,
and let `q` be a surjection onto an admissible genuine representation. If `q` induces a nonzero
map on the summand of `w`, then every nonzero intertwiner from the principal series of `P` to
that of `P^w` kills the kernel of `q`: `ker q ⊆ ker I`. -/
theorem ker_le_of_directSumι_comp_ne_zero (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (P : KPPrincipalSeriesCharacter σ D ε) (hreg : IsKPRegular σ P.centralCharacter)
    (g' : Equiv.Perm (Fin r) → σ.Extension) (hg' : ∀ w, projection σ (g' w) = permutation r F w)
    (φ : letI := D.topology
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj (P.principalSeries hn)).obj ≅
        SmoothRep.directSum fun w => (P.weylTwist (hg' w)).torusRepresentation.obj)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε) (q : P.principalSeries hn ⟶ Y)
    (hq : letI := D.topology; Function.Surjective (SmoothRep.hom q.hom))
    (hY : letI := D.topology; Y.obj.IsAdmissible) (w : Equiv.Perm (Fin r))
    (hw : letI := D.topology
      SmoothRep.directSumι (fun w => (P.weylTwist (hg' w)).torusRepresentation.obj) w ≫ φ.inv ≫
        ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map q).hom ≠ 0)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist (hg' w))} (hI : I ≠ 0) :
    letI := D.topology
    (SmoothRep.hom q.hom).ker ≤ I.ker := by
  let _ := D.topology
  have hirr := (P.weylTwist (hg' w)).isIrreducible_torusRepresentation hn
  have hinj : Function.Injective (SmoothRep.hom
      (SmoothRep.directSumι (fun w => (P.weylTwist (hg' w)).torusRepresentation.obj) w ≫ φ.inv ≫
        ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).map q).hom)) := by
    have := hirr
    refine (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right fun h => hw ?_
    rw [smoothRep_eq_zero_iff]
    intro x
    rw [h]
    rfl
  exact P.ker_le_of_isSubrepresentation_jacquet hn hadj (P.weylTwist (hg' w)) hreg hI Y q hq hY
    ⟨_, hinj⟩

end KPPrincipalSeriesCharacter

/-- The image of a nonzero intertwiner between principal series is nonzero. -/
theorem nontrivial_kpPrincipalSeriesIntertwinerImage {P Q : KPPrincipalSeriesCharacter σ D ε}
    {I : KPPrincipalSeriesIntertwiner hn P Q} (hI : I ≠ 0) :
    letI := D.topology
    Nontrivial (kpPrincipalSeriesIntertwinerImage hn I).obj := by
  let _ := D.topology
  obtain ⟨v, hv⟩ : ∃ v, I v ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (Representation.IntertwiningMap.ext (LinearMap.ext h))
  refine ⟨⟨SmoothRep.hom (kpImageCorestriction hn I).hom v, 0, fun h0 => hv ?_⟩⟩
  have hmem : v ∈ (SmoothRep.hom (kpImageCorestriction hn I).hom).ker := h0
  rw [kpImageCorestriction_ker] at hmem
  exact hmem

end DetectKernel

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

include hϖ in
/-- Kazhdan–Patterson, Proposition I.2.3(b): at an exceptional character every standard
integral converges absolutely for some Haar measure. -/
theorem exists_hasKPIntertwiningIntegral_of_isKPExceptionalCharacter
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (w : Equiv.Perm (Fin (s + 1))) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F w) :
    ∃ μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g),
      (letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure) ∧
      ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
        HasKPIntertwiningIntegral hn P hg μ I := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hF : (Measure.addHaar : Measure F).IsAddHaarMeasure := inferInstance
  have hπ := ord_eq_one_of_isUniformizingElement hϖ
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn Measure.addHaar hF w g
  exact ⟨μ, hμ.1, kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε P w g hg ϖ hπ
    (fun a b hab _ => norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _
      hP hπ hab) μ hμ.1⟩

include hϖ in
/-- Kazhdan–Patterson, Theorem I.2.9(e): at an exceptional character, the normalized Borel
Jacquet module of the image of the longest standard integral is the torus representation of the
longest Weyl twist. The Jacquet module of the principal series is the direct sum of the
Weyl-twisted torus representations; the summand of every `w ≠ w₀` maps to zero in the Jacquet
module of the image, since otherwise the kernel of the longest integral would lie in the kernel
of the integral along `w`. -/
theorem nonempty_jacquet_kpPrincipalSeriesIntertwinerImage
    (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀) :
    Nonempty ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).obj
      (kpPrincipalSeriesIntertwinerImage hn I₀) ≅ (P.weylTwist h₀).torusRepresentation) := by
  let _ := D.topology
  let E := kpPrincipalSeriesIntertwinerImage hn I₀
  let p : P.principalSeries hn ⟶ E := kpImageCorestriction hn I₀
  have hp : Function.Surjective (SmoothRep.hom p.hom) := kpImageCorestriction_surjective hn I₀
  have hpker : (SmoothRep.hom p.hom).ker = I₀.ker := kpImageCorestriction_ker hn I₀
  have hreg := isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ _ hP
  choose g' hg' using fun w =>
    NormalizedTwoCocycle.Extension.projection_surjective σ (permutation (s + 1) F w)
  obtain ⟨φ⟩ := (kpPrincipalBorelJacquet F (s + 1) n σ D hn ε P g' hg').2 hreg
  let τ := fun w => (P.weylTwist (hg' w)).torusRepresentation.obj
  let Ψ := φ.inv ≫ ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map p).hom
  have hΨ : Function.Surjective (SmoothRep.hom Ψ) := by
    intro y
    obtain ⟨x, rfl⟩ := kpJacquet_map_surjective hn p hp y
    refine ⟨SmoothRep.hom φ.hom x, ?_⟩
    change SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map p).hom
      (SmoothRep.hom φ.inv (SmoothRep.hom φ.hom x)) = _
    rw [iso_inv_hom_apply]
  have hI0 : I₀ ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ₀ hI₀
  have hE : Nontrivial E.obj := nontrivial_kpPrincipalSeriesIntertwinerImage hn hI0
  have hJE := P.nontrivial_jacquet_of_surjective hn E p hp hE
  have hEadm : E.obj.IsAdmissible :=
    kpGenuine_isAdmissible_of_surjective p hp (P.isAdmissible_principalSeries hn)
  have h0 : ∀ w, w ≠ Fin.revPerm → SmoothRep.directSumι τ w ≫ Ψ = 0 := by
    intro w hw
    by_contra hne
    obtain ⟨μ, hμ, Iw, hIw⟩ :=
      exists_hasKPIntertwiningIntegral_of_isKPExceptionalCharacter hϖ hn H c hA hσ hP w (hg' w)
    have hle := P.ker_le_of_directSumι_comp_ne_zero hn hadj hreg g' hg' φ E p hp hEadm w hne
      (HasKPIntertwiningIntegral.ne_zero hn hμ hIw)
    rw [hpker] at hle
    exact HasKPIntertwiningIntegral.not_ker_le_of_ne_revPerm hϖ hn H c hA hσ hrat hweyl hP hμ₀ hI₀
      hw hμ hIw hle
  have hirr := (P.weylTwist (hg' Fin.revPerm)).isIrreducible_torusRepresentation hn
  obtain ⟨e₁⟩ := nonempty_iso_of_directSumι_comp_eq_zero τ Ψ hΨ Fin.revPerm h0 hirr
  obtain ⟨e₂⟩ := KPPrincipalSeriesCharacter.nonempty_torusRepresentation_iso hn
    (P.weylTwist (hg' Fin.revPerm)) (P.weylTwist h₀)
    (kpWeylTwist_eq σ (hg' Fin.revPerm) h₀ P.centralCharacter)
  exact ⟨ObjectProperty.isoMk _ (e₁.symm ≪≫ (ObjectProperty.ι _).mapIso e₂)⟩

set_option maxHeartbeats 1000000 in
include hϖ in
/-- Kazhdan–Patterson, proof of Theorem I.2.9(a): at an exceptional character, the image of the
longest standard integral is irreducible. A nonzero invariant subspace `S` of the image maps nonzero into
the principal series of `P^{w₀}`, so by Lemma I.2.7 its Jacquet module is nonzero; since the
Jacquet module of the image is irreducible, the Jacquet module of the quotient by `S` vanishes,
and since a nonzero quotient of a principal series has nonzero Jacquet module
(`kpPrincipalSeriesQuotientJacquet`; Kazhdan–Patterson cite Bernstein–Zelevinsky, §2.4), this
quotient of the principal series of `P` is zero. -/
theorem isIrreducible_kpPrincipalSeriesIntertwinerImage
    (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀) :
    letI := D.topology
    (kpPrincipalSeriesIntertwinerImage hn I₀).obj.representation.IsIrreducible := by
  let _ := D.topology
  let E := kpPrincipalSeriesIntertwinerImage hn I₀
  let Q := P.weylTwist h₀
  let p : P.principalSeries hn ⟶ E := kpImageCorestriction hn I₀
  have hp : Function.Surjective (SmoothRep.hom p.hom) := kpImageCorestriction_surjective hn I₀
  obtain ⟨e⟩ := nonempty_jacquet_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj hrat
    hweyl hP hμ₀ hI₀
  have hJirr : ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).obj
      E).obj.representation.IsIrreducible :=
    isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) (Q.isIrreducible_torusRepresentation hn)
  have hEadm : E.obj.IsAdmissible :=
    kpGenuine_isAdmissible_of_surjective p hp (P.isAdmissible_principalSeries hn)
  have hQnt := nontrivial_of_isIrreducible (Q.isIrreducible_torusRepresentation hn)
  have hEnt : Nontrivial E.obj :=
    nontrivial_kpPrincipalSeriesIntertwinerImage hn (HasKPIntertwiningIntegral.ne_zero hn hμ₀ hI₀)
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · obtain ⟨x, hx⟩ := exists_ne (0 : E.obj)
    intro h
    have hmem : x ∈ (⊤ : Subrepresentation E.obj.representation) := trivial
    rw [← h] at hmem
    exact hx ((Submodule.mem_bot ℂ).mp hmem)
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  obtain ⟨x₀, hx₀S, hx₀⟩ := exists_mem_ne_zero_of_ne_bot hS
  let ιS := kpGenuineSubι E S
  have hιS := kpGenuineSubι_injective E S
  let ιE := kpGenuineSubι (Q.principalSeries hn) I₀.range
  have hιE := kpGenuineSubι_injective (Q.principalSeries hn) I₀.range
  obtain ⟨y₀, hy₀⟩ : ∃ y, SmoothRep.hom ιS.hom y = x₀ := by
    have hmem : x₀ ∈ (SmoothRep.hom ιS.hom).range := by
      rw [kpGenuineSubι_range]
      exact hx₀S
    exact hmem
  have hSubnt : Nontrivial (kpGenuineSub E S).obj :=
    ⟨⟨y₀, 0, fun h => hx₀ (by rw [← hy₀, h, map_zero])⟩⟩
  have hSubadm : (kpGenuineSub E S).obj.IsAdmissible :=
    kpGenuine_isAdmissible_of_injective ιS hιS hEadm
  obtain ⟨jτ, hjτ⟩ := (hadj F (s + 1) n σ D hn ε Q (kpGenuineSub E S).obj hSubadm).mpr
    ⟨(ιS ≫ ιE).hom, ne_zero_of_injective _ (hιE.comp hιS)⟩
  obtain ⟨t, ht⟩ := exists_ne (0 : Q.torusRepresentation.obj)
  have hJι_inj := kpJacquet_map_injective hn ιS hιS
  have hJι_ne : SmoothRep.hom
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ιS).hom ≠ 0 := by
    intro h0
    apply ht
    apply hjτ
    apply hJι_inj
    rw [h0]
    rfl
  have hJι_surj : Function.Surjective (SmoothRep.hom
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ιS).hom) := by
    have := hJirr
    exact (Representation.IsIrreducible.surjective_or_eq_zero _).resolve_right hJι_ne
  have hex := kpJacquet_map_range_eq_ker hn ιS (kpGenuineMkQ E S) (kpGenuineMkQ_surjective E S)
    (kpGenuine_range_eq_ker E S)
  have hzero : ∀ z, SmoothRep.hom
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map
        (kpGenuineMkQ E S)).hom z = 0 := by
    intro z
    obtain ⟨y, rfl⟩ := hJι_surj z
    exact hex.le (LinearMap.mem_range_self _ y)
  by_contra hne
  have hQuotnt : Nontrivial (kpGenuineQuot E S).obj := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    refine ⟨⟨SmoothRep.hom (kpGenuineMkQ E S).hom x, 0, fun h0 => hx ?_⟩⟩
    have hmem : x ∈ (SmoothRep.hom (kpGenuineMkQ E S).hom).ker := h0
    rwa [kpGenuineMkQ_ker] at hmem
  have hsurj : Function.Surjective (SmoothRep.hom (p ≫ kpGenuineMkQ E S).hom) := by
    intro y
    obtain ⟨x, rfl⟩ := kpGenuineMkQ_surjective E S y
    obtain ⟨v, rfl⟩ := hp x
    exact ⟨v, rfl⟩
  obtain ⟨⟨a, b, hab⟩⟩ :=
    P.nontrivial_jacquet_of_surjective hn (kpGenuineQuot E S) (p ≫ kpGenuineMkQ E S) hsurj hQuotnt
  obtain ⟨a', rfl⟩ := kpJacquet_map_surjective hn (kpGenuineMkQ E S) (kpGenuineMkQ_surjective E S) a
  obtain ⟨b', rfl⟩ := kpJacquet_map_surjective hn (kpGenuineMkQ E S) (kpGenuineMkQ_surjective E S) b
  exact hab (by rw [hzero, hzero])

set_option maxHeartbeats 1000000 in
include hϖ in
/-- Kazhdan–Patterson, Theorem I.2.9(a): at an exceptional character, the image of the longest
standard integral is the unique irreducible subrepresentation of the principal series of
`P^{w₀}`. An irreducible subrepresentation meeting the image trivially would embed in the
quotient by the image; by Lemma I.2.7 its Jacquet module contains the torus representation of
`P^{w₀}`, whose central character occurs only once in the Jacquet module of the principal series
of `P^{w₀}`, where it is the Jacquet module of the image. -/
theorem isIrreducibleSocle_kpPrincipalSeriesIntertwinerImage
    (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀) :
    letI := D.topology
    IsIrreducibleSocle ((P.weylTwist h₀).principalSeries hn).obj.representation
      (kpPrincipalSeriesIntertwinerImage hn I₀).obj.representation := by
  let _ := D.topology
  let Q := P.weylTwist h₀
  let VQ := Q.principalSeries hn
  have hEirr := isIrreducible_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj hrat hweyl
    hP hμ₀ hI₀
  obtain ⟨e⟩ := nonempty_jacquet_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj hrat
    hweyl hP hμ₀ hI₀
  let ιE := kpGenuineSubι VQ I₀.range
  have hιE := kpGenuineSubι_injective VQ I₀.range
  refine ⟨hEirr, SmoothRep.hom ιE.hom, hιE, fun W' _ _ π' hπ' j' hj' => ?_⟩
  suffices hx : ∃ x, j' x ∈ I₀.range ∧ j' x ≠ 0 by
    obtain ⟨x, hxI, hx0⟩ := hx
    have h1 : j'.range ≤ I₀.range := range_le_of_apply_mem hπ' j' I₀.range hxI hx0
    obtain ⟨y, hy⟩ : ∃ y, SmoothRep.hom ιE.hom y = j' x := by
      have hmem : j' x ∈ (SmoothRep.hom ιE.hom).range := by
        rw [kpGenuineSubι_range]
        exact hxI
      exact hmem
    have h2 : (SmoothRep.hom ιE.hom).range ≤ j'.range :=
      range_le_of_apply_mem hEirr (SmoothRep.hom ιE.hom) j'.range (x := y)
        ⟨x, hy.symm⟩ fun h => hx0 (hy.symm.trans h)
    have h3 : j'.range = (SmoothRep.hom ιE.hom).range := by
      rw [kpGenuineSubι_range] at h2 ⊢
      exact le_antisymm h1 h2
    change j'.range.toSubmodule = (SmoothRep.hom ιE.hom).range.toSubmodule
    rw [h3]
  by_contra hcon
  push Not at hcon
  let ι₀ := kpGenuineSubι VQ j'.range
  have hι₀ := kpGenuineSubι_injective VQ j'.range
  let mk := kpGenuineMkQ VQ I₀.range
  have hcomp : Function.Injective (SmoothRep.hom (ι₀ ≫ mk).hom) := by
    intro y y' hyy'
    apply hι₀
    have hd : SmoothRep.hom ι₀.hom (y - y') ∈ (SmoothRep.hom mk.hom).ker := by
      change SmoothRep.hom mk.hom (SmoothRep.hom ι₀.hom (y - y')) = 0
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hyy'
    rw [kpGenuineMkQ_ker] at hd
    have hr : SmoothRep.hom ι₀.hom (y - y') ∈ (SmoothRep.hom ι₀.hom).range := ⟨y - y', rfl⟩
    rw [kpGenuineSubι_range] at hr
    obtain ⟨x, hx⟩ := hr
    have hx' : j' x = SmoothRep.hom ι₀.hom (y - y') := hx
    have h0 : j' x = 0 := hcon x (by rw [hx']; exact hd)
    rw [← sub_eq_zero, ← map_sub, ← hx', h0]
  have hW'nt := nontrivial_of_isIrreducible hπ'
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : W')
  obtain ⟨y₁, hy₁⟩ : ∃ y, SmoothRep.hom ι₀.hom y = j' x₁ := by
    have hmem : j' x₁ ∈ (SmoothRep.hom ι₀.hom).range := by
      rw [kpGenuineSubι_range]
      exact ⟨x₁, rfl⟩
    exact hmem
  have hW₀nt : Nontrivial (kpGenuineSub VQ j'.range).obj :=
    ⟨⟨y₁, 0, fun h => hx₁ (hj' (by rw [← hy₁, h, map_zero, map_zero]))⟩⟩
  have hW₀adm : (kpGenuineSub VQ j'.range).obj.IsAdmissible :=
    kpGenuine_isAdmissible_of_injective ι₀ hι₀ (Q.isAdmissible_principalSeries hn)
  obtain ⟨jτ, hjτ⟩ := (hadj F (s + 1) n σ D hn ε Q (kpGenuineSub VQ j'.range).obj hW₀adm).mpr
    ⟨ι₀.hom, ne_zero_of_injective _ hι₀⟩
  have hQnt := nontrivial_of_isIrreducible (Q.isIrreducible_torusRepresentation hn)
  obtain ⟨t₀, ht₀⟩ := exists_ne (0 : Q.torusRepresentation.obj)
  have hQreg : IsKPRegular σ Q.centralCharacter :=
    isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ _ hP h₀
  choose g' hg' using fun w =>
    NormalizedTwoCocycle.Extension.projection_surjective σ (permutation (s + 1) F w)
  obtain ⟨φQ⟩ := (kpPrincipalBorelJacquet F (s + 1) n σ D hn ε Q g' hg').2 hQreg
  let τ := fun w => (Q.weylTwist (hg' w)).torusRepresentation.obj
  let χ := fun w => (Q.weylTwist (hg' w)).centralCharacter
  have hχ : Function.Injective χ := fun w w' h =>
    eq_of_kpWeylTwist_eq_kpWeylTwist σ hQreg (hg' w) (hg' w') h
  have hτ : ∀ w (z : Subgroup.center (leviPreimage (BlockShape.singletons (s + 1)) σ)) (v : τ w),
      (τ w).representation z v = (χ w z : ℂ) • v := fun w z v =>
    (Q.weylTwist (hg' w)).torusRepresentation_apply_center z v
  have hχ1 : χ 1 = Q.centralCharacter := kpWeylTwist_one σ (hg' 1) Q.centralCharacter
  have hirr1 := (Q.weylTwist (hg' 1)).isIrreducible_torusRepresentation hn
  let e' := (ObjectProperty.ι _).mapIso e
  have hJEnt : Nontrivial ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).obj
      (kpGenuineSub VQ I₀.range)).obj :=
    ⟨⟨SmoothRep.hom e'.inv t₀, 0, fun h => ht₀ (by
      rw [← iso_hom_inv_apply e' t₀, h]
      exact (SmoothRep.hom e'.hom).toLinearMap.map_zero)⟩⟩
  obtain ⟨a, ha⟩ := exists_apply_eq_of_central τ χ hχ hτ 1 hirr1 φQ
    ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ιE).hom
    (jτ ≫ ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ι₀).hom)
    (fun z a => by
      rw [hχ1]
      exact apply_eq_smul_of_iso e' (fun b => Q.torusRepresentation_apply_center z b) a)
    (fun z b => by
      rw [hχ1]
      exact Q.torusRepresentation_apply_center z b)
    (ne_zero_of_injective _ (kpJacquet_map_injective hn ιE hιE)) t₀
  have hexQ := kpJacquet_map_range_eq_ker hn ιE mk (kpGenuineMkQ_surjective VQ I₀.range)
    (kpGenuine_range_eq_ker VQ I₀.range)
  have hz : SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map mk).hom
      (SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ιE).hom a)
      = 0 :=
    hexQ.le (LinearMap.mem_range_self _ a)
  have hinj := kpJacquet_map_injective hn (ι₀ ≫ mk) hcomp
  have ha' : SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ι₀).hom
      (SmoothRep.hom jτ t₀) =
      SmoothRep.hom ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map ιE).hom a :=
    ha.symm
  have hfin : SmoothRep.hom
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map (ι₀ ≫ mk)).hom
      (SmoothRep.hom jτ t₀) = 0 := by
    refine (kpJacquet_map_comp_apply hn ι₀ mk (SmoothRep.hom jτ t₀)).trans ?_
    rw [ha']
    exact hz
  have h1 : SmoothRep.hom jτ t₀ = 0 := by
    apply hinj
    rw [hfin]
    exact (SmoothRep.hom
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map
        (ι₀ ≫ mk)).hom).toLinearMap.map_zero.symm
  exact ht₀ (hjτ (h1.trans (SmoothRep.hom jτ).toLinearMap.map_zero.symm))

set_option maxHeartbeats 1000000 in
include hϖ in
/-- Kazhdan–Patterson, Theorem I.2.9(b): at an exceptional character, the image of the longest
standard integral is the unique irreducible quotient of the principal series of `P`. For an
irreducible quotient `Y` of the principal series of `P`, the Jacquet module of `Y` is nonzero
(`kpPrincipalSeriesQuotientJacquet`; Kazhdan–Patterson cite Bernstein–Zelevinsky, §2.4), so some Weyl summand of the Jacquet module of the principal series maps nonzero
to it; by Lemma I.2.7 the kernel of the quotient map then lies in the kernel of the standard
integral along that Weyl element, hence in the kernel of the longest integral. Since `Y` is
irreducible and the longest integral is nonzero, the two kernels agree. -/
theorem isIrreducibleHead_kpPrincipalSeriesIntertwinerImage
    (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {P : KPPrincipalSeriesCharacter σ D ε}
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} {h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm}
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    (hμ₀ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g₀; μ₀.IsHaarMeasure)
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀) :
    letI := D.topology
    IsIrreducibleHead (P.principalSeries hn).obj.representation
      (kpPrincipalSeriesIntertwinerImage hn I₀).obj.representation := by
  let _ := D.topology
  let VP := P.principalSeries hn
  let E := kpPrincipalSeriesIntertwinerImage hn I₀
  let p : VP ⟶ E := kpImageCorestriction hn I₀
  have hp : Function.Surjective (SmoothRep.hom p.hom) := kpImageCorestriction_surjective hn I₀
  have hpker : (SmoothRep.hom p.hom).ker = I₀.ker := kpImageCorestriction_ker hn I₀
  have hEirr := isIrreducible_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj hrat hweyl
    hP hμ₀ hI₀
  have hI0 : I₀ ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ₀ hI₀
  refine ⟨hEirr, SmoothRep.hom p.hom, hp, fun W' _ _ π' hπ' q' hq' => ?_⟩
  change q'.ker.toSubmodule = (SmoothRep.hom p.hom).ker.toSubmodule
  rw [hpker]
  have hle : q'.ker ≤ I₀.ker := by
    let K := q'.ker
    let Y := kpGenuineQuot VP K
    let mk := kpGenuineMkQ VP K
    have hmk := kpGenuineMkQ_surjective VP K
    have hW'nt := nontrivial_of_isIrreducible hπ'
    have hYnt : Nontrivial Y.obj := by
      obtain ⟨y, hy⟩ := exists_ne (0 : W')
      obtain ⟨x, rfl⟩ := hq' y
      refine ⟨⟨SmoothRep.hom mk.hom x, 0, fun h0 => hy ?_⟩⟩
      have hmem : x ∈ (SmoothRep.hom mk.hom).ker := h0
      rw [kpGenuineMkQ_ker] at hmem
      exact hmem
    have hYadm : Y.obj.IsAdmissible :=
      kpGenuine_isAdmissible_of_surjective mk hmk (P.isAdmissible_principalSeries hn)
    have hJY := P.nontrivial_jacquet_of_surjective hn Y mk hmk hYnt
    have hreg := isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ _ hP
    choose g' hg' using fun w =>
      NormalizedTwoCocycle.Extension.projection_surjective σ (permutation (s + 1) F w)
    obtain ⟨φ⟩ := (kpPrincipalBorelJacquet F (s + 1) n σ D hn ε P g' hg').2 hreg
    let τ := fun w => (P.weylTwist (hg' w)).torusRepresentation.obj
    let Ψ := φ.inv ≫ ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map mk).hom
    have hΨ : Ψ ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hJY
      intro h0
      have hz : ∀ a', SmoothRep.hom
          ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map mk).hom a' = 0 := by
        intro a'
        have h1 := (smoothRep_eq_zero_iff Ψ).mp h0 (SmoothRep.hom φ.hom a')
        change SmoothRep.hom
          ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).map mk).hom
          (SmoothRep.hom φ.inv (SmoothRep.hom φ.hom a')) = 0 at h1
        rwa [iso_inv_hom_apply] at h1
      obtain ⟨a', rfl⟩ := kpJacquet_map_surjective hn mk hmk a
      obtain ⟨b', rfl⟩ := kpJacquet_map_surjective hn mk hmk b
      exact hab (by rw [hz, hz])
    obtain ⟨w, hw⟩ := exists_directSumι_comp_ne_zero τ Ψ hΨ
    obtain ⟨μ, hμ, Iw, hIw⟩ :=
      exists_hasKPIntertwiningIntegral_of_isKPExceptionalCharacter hϖ hn H c hA hσ hP w (hg' w)
    have hle := P.ker_le_of_directSumι_comp_ne_zero hn hadj hreg g' hg' φ Y mk hmk hYadm w hw
      (HasKPIntertwiningIntegral.ne_zero hn hμ hIw)
    rw [kpGenuineMkQ_ker] at hle
    exact hle.trans (HasKPIntertwiningIntegral.ker_le_ker_revPerm hn H c hA hσ hP hμ₀ hI₀ hμ hIw)
  refine congrArg Subrepresentation.toSubmodule (le_antisymm hle ?_)
  intro x hx
  let C : Subrepresentation π' :=
    { toSubmodule := I₀.ker.toSubmodule.map q'.toLinearMap
      apply_mem_toSubmodule := fun g w hw => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
        exact Submodule.mem_map.mpr ⟨_, I₀.ker.apply_mem_toSubmodule g hy,
          Representation.IntertwiningMap.isIntertwining _ _ q' g y⟩ }
  have := hπ'
  rcases IsSimpleOrder.eq_bot_or_eq_top C with hC | hC
  · have hmem : q' x ∈ C := Submodule.mem_map_of_mem hx
    rw [hC] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  · exfalso
    apply hI0
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    have hmem : q' v ∈ C := by
      rw [hC]
      trivial
    obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.mp hmem
    have hyv' : q' y = q' v := hyv
    have hd : v - y ∈ q'.ker := by
      change q' (v - y) = 0
      rw [map_sub, hyv', sub_self]
    have hd' : I₀ (v - y) = 0 := hle hd
    have hy' : I₀ y = 0 := hy
    change I₀ v = 0
    rw [map_sub, hy', sub_zero] at hd'
    exact hd'

/-- Kazhdan–Patterson, Theorem I.2.9(a), (b) and (e) at a fixed cover, from Lemma I.2.7, the
rationality of the standard integrals and the normalized Weyl relation of Theorem I.2.6. -/
theorem kpExceptionalImageAtCover_of (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : ∀ (D : LocalSplitData (projection σ))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      KPIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    (hweyl : ∀ (D : LocalSplitData (projection σ))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ) :
    KPExceptionalImageAtCover σ H c hn hA hσ := by
  intro D ε P hP g hg
  dsimp only
  intro μ hμ
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  have hπ := ord_eq_one_of_isUniformizingElement hϖ
  refine ⟨kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε P Fin.revPerm g hg ϖ hπ
    (fun a b hab _ => norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _
      hP hπ hab) μ hμ, fun I hI => ⟨?_, ?_, ?_⟩⟩
  · exact isIrreducibleSocle_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj (hrat D ε)
      (hweyl D ε) hP hμ hI
  · exact isIrreducibleHead_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj (hrat D ε)
      (hweyl D ε) hP hμ hI
  · exact nonempty_jacquet_kpPrincipalSeriesIntertwinerImage hϖ hn H c hA hσ hadj (hrat D ε)
      (hweyl D ε) hP hμ hI

end Main

/-- Kazhdan–Patterson, Theorem I.2.9(a), (b) and (e), from Lemma I.2.7, the rationality of the
standard integrals and the normalized Weyl relation of Theorem I.2.6. -/
theorem kpExceptionalImage_of (hadj : KPPrincipalBorelAdjunctionStatement.{u})
    (hrat : KPIntertwiningRationalityStatement.{u})
    (hweyl : KPNormalizedWeylIntertwiningStatement.{u}) :
    KPExceptionalImageStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  intro hA σ hσ
  exact kpExceptionalImageAtCover_of hn H c hA hσ hadj
    (fun D ε => hrat F s n hζ hn H hH c hc ψ hψ D ε hσ)
    (fun D ε => hweyl F s n hζ hn H hH c hc ψ hψ D ε hσ)

end Langlands.KazhdanPatterson
