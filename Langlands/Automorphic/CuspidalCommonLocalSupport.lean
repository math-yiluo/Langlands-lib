import Langlands.Automorphic.IsobaricLocalSupportUniverse
import Langlands.Automorphic.IsobaricSupportLattice
import Langlands.Automorphic.CuspidalArithmeticSpectralTransportProof
import Langlands.Representation.Aubert.SupportGrading
import Langlands.Representation.Category.UniverseLift

/-!
# A common local supercuspidal support for two cuspidal classes

Let `S`, `S'` be cuspidal realizations of `GL_(r+1)` over a number field and `P`, `P'`
spectral presentations of them whose local components at a finite place `v` are equivalent.
These components need not be irreducible. Choose presentations `Q`, `Q'` of `S`, `S'` whose
components are irreducible at every finite place. Since `S` is irreducible, its local
representation at `v` is `Q_v`-isotypic, hence so is the component of `P`; likewise the
component of `P'` is `Q'_v`-isotypic. A nonzero representation isotypic of two irreducible types
forces the types to be equivalent, so `Q_v ≅ Q'_v`. A supercuspidal support of this common
irreducible component (Zelevinsky 1980, Proposition 1.10, as
`Aubert.SupportGrading.exists_isSupercuspidalSupport`) is a local supercuspidal support at `v`
of the one-constituent data of both classes.

The module also records how the local components of a presentation pulled back along a ring
isomorphism of number fields compare with the original ones.
-/

noncomputable section

universe uL uK uP uQ uR uV

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Langlands.CompactSplitting

variable {G : Type*} [Group G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- A nonzero representation entirely of each of two irreducible types forces the two types
to be equivalent. -/
theorem nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (τ : Representation ℂ G U)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Nontrivial U]
    (hρ : isotypicPart ρ τ = ⊤) (hσ : isotypicPart σ τ = ⊤) : Nonempty (ρ.Equiv σ) := by
  obtain ⟨f, hf⟩ : ∃ f : ρ.IntertwiningMap τ, f ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have hbot : isotypicPart ρ τ = ⊥ := by
      simp only [isotypicPart, h]
      simp
    have : (⊤ : Submodule ℂ U) = ⊥ := hρ.symm.trans hbot
    exact top_ne_bot this
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hσρ : isotypicPart σ ρ = ⊤ := by
    rw [← isotypicPart_comap_of_injective σ ρ τ f hinj, hσ, Submodule.comap_top]
  obtain ⟨e⟩ := nonempty_equiv_of_isotypicPart_eq_top σ ρ hσρ
  exact ⟨e.symm⟩

/-- A representation embedding into one entirely of an irreducible type is entirely of
that type. -/
theorem isotypicPart_eq_top_of_injective_of_eq_top
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (τ : Representation ℂ G U)
    [ρ.IsIrreducible] (f : σ.IntertwiningMap τ) (hf : Function.Injective f)
    (h : isotypicPart ρ τ = ⊤) : isotypicPart ρ σ = ⊤ := by
  rw [← isotypicPart_comap_of_injective ρ σ τ f hf, h, Submodule.comap_top]

end Langlands.CompactSplitting


namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport

local instance commonSupportRationalAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions M n) := Submodule.addCommGroup _
local instance commonSupportContinuousAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions M n) := Submodule.addCommGroup _
local instance commonSupportSmoothAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions M n) := Submodule.addCommGroup _
local instance commonSupportFormsAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (AutomorphicForms M n) := Submodule.addCommGroup _
local instance commonSupportStableAddCommGroup {M : Type*} [Field M] [NumberField M]
    (n : ℕ) : AddCommGroup (StableAutomorphicFunctions M n) := Submodule.addCommGroup _
local instance commonSupportOperatorSpaceAddCommGroup {M : Type*} [Field M] [NumberField M]
    {n : ℕ} (S : OperatorRealization M n) : AddCommGroup S.Space := Submodule.addCommGroup _
local instance commonSupportSpaceAddCommGroup {M : Type*} [Field M] [NumberField M]
    {n : ℕ} {v : FinitePlace M} (S : LocalRealization M n v) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

section Field

variable {L : Type uL} [Field L] [NumberField L] [CompactSpace (AdeleQuotient L)]

namespace OperatorRealization

open Langlands.Global.FiniteAdelicGL Langlands.CompactSplitting

/-- If an irreducible local representation embeds into the local representation of an
irreducible realization, that local representation is entirely of its type. -/
theorem isotypicPart_eq_top_of_injective {n : ℕ} (S : OperatorRealization L n)
    [S.IsIrreducible] (v : FinitePlace L)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FiniteLocalGL L n v) V) [ρ.IsIrreducible]
    (f : ρ.IntertwiningMap (S.localRepresentation v)) (hf : Function.Injective f) :
    isotypicPart ρ (S.localRepresentation v) = ⊤ := by
  have : Nontrivial ρ.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (FiniteLocalGL L n v)) ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  have hne : isotypicPart ρ (S.localRepresentation v) ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hm := range_le_isotypicPart ρ (S.localRepresentation v) f
      (show f x ∈ LinearMap.range f.toLinearMap from ⟨x, rfl⟩)
    rw [hbot, Submodule.mem_bot] at hm
    exact hx (hf (hm.trans (map_zero f).symm))
  exact S.isotypicPart_eq_top_of_ne_bot v ρ hne

end OperatorRealization

namespace CuspidalSpectralPresentation

variable {r : ℕ}

/-- If presentations `P`, `P'` of two cuspidal realizations have equivalent local components
at `v`, then irreducible local components at `v` of any presentations `Q`, `Q'` of them are
equivalent. -/
theorem nonempty_localComponent_equiv_of_equiv {S S' : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{uL, uP} S)
    (P' : CuspidalSpectralPresentation.{uL, uQ} S')
    (Q : CuspidalSpectralPresentation.{uL, uR} S)
    (Q' : CuspidalSpectralPresentation.{uL, uV} S') (v : FinitePlace L)
    (h : Nonempty ((P.localComponent v).representation.Equiv
      (P'.localComponent v).representation))
    (hQ : (Q.localComponent v).IsIrreducible) (hQ' : (Q'.localComponent v).IsIrreducible) :
    Nonempty ((Q.localComponent v).representation.Equiv
      (Q'.localComponent v).representation) := by
  obtain ⟨e⟩ := h
  have : S.realization.IsIrreducible := S.irreducible
  have : S'.realization.IsIrreducible := S'.irreducible
  have : (Q.localComponent v).representation.IsIrreducible := hQ
  have : (Q'.localComponent v).representation.IsIrreducible := hQ'
  -- The local representation of `S` is `Q_v`-isotypic, so is the component of `P`.
  have hQtop : CompactSplitting.isotypicPart (Q.localComponent v).representation
      (S.realization.localRepresentation v) = ⊤ :=
    S.realization.isotypicPart_eq_top_of_injective v _
      (S.realization.localSubspaceInclusion v _ (Q.localComponent_le_full v))
      (S.realization.localSubspaceInclusion_injective v _ (Q.localComponent_le_full v))
  have hQ'top : CompactSplitting.isotypicPart (Q'.localComponent v).representation
      (S'.realization.localRepresentation v) = ⊤ :=
    S'.realization.isotypicPart_eq_top_of_injective v _
      (S'.realization.localSubspaceInclusion v _ (Q'.localComponent_le_full v))
      (S'.realization.localSubspaceInclusion_injective v _ (Q'.localComponent_le_full v))
  have hPQ : CompactSplitting.isotypicPart (Q.localComponent v).representation
      (P.localComponent v).representation = ⊤ :=
    CompactSplitting.isotypicPart_eq_top_of_injective_of_eq_top _ _ _
      (S.realization.localSubspaceInclusion v _ (P.localComponent_le_full v))
      (S.realization.localSubspaceInclusion_injective v _ (P.localComponent_le_full v)) hQtop
  have hP'Q' : CompactSplitting.isotypicPart (Q'.localComponent v).representation
      (P'.localComponent v).representation = ⊤ :=
    CompactSplitting.isotypicPart_eq_top_of_injective_of_eq_top _ _ _
      (S'.realization.localSubspaceInclusion v _ (P'.localComponent_le_full v))
      (S'.realization.localSubspaceInclusion_injective v _ (P'.localComponent_le_full v)) hQ'top
  have hP'Q : CompactSplitting.isotypicPart (Q.localComponent v).representation
      (P'.localComponent v).representation = ⊤ :=
    CompactSplitting.isotypicPart_eq_top_of_injective_of_eq_top _ _ _
      e.symm.toIntertwiningMap e.symm.injective hPQ
  have : Nontrivial (P'.localComponent v).Space := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro h
    exact P'.localComponent_ne_bot v (Subrepresentation.toSubmodule_injective h)
  exact CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top_of_nontrivial _ _
    (P'.localComponent v).representation hP'Q hP'Q'

end CuspidalSpectralPresentation

namespace IsobaricData

open Langlands.Global.CompletionPadic VirtualRepresentation.PadicSupercuspidal

set_option maxHeartbeats 800000 in
/-- If presentations `P`, `P'` of cuspidal realizations `S`, `S'` have equivalent local
components at a finite place `v`, the one-constituent data of `S` and of `S'` have a common
local supercuspidal support at `v`, over the completion at `v` with the identity as
identification, attached through presentations with factors in any universe `uR`. -/
theorem exists_common_hasLocalSupercuspidalSupport_ofCuspidal {r : ℕ}
    {S S' : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{uL, uP} S)
    (P' : CuspidalSpectralPresentation.{uL, uQ} S') (v : FinitePlace L)
    (h : Nonempty ((P.localComponent v).representation.Equiv
      (P'.localComponent v).representation))
    {p : ℕ} [Fact p.Prime] (hp : residuePrime v = p) :
    ∃ s : Multiset (Σ k : ℕ, Correspondence.SupercuspidalAutomorphicClass.{uL, max uL uV}
        (padicFieldAt v hp) k.succPNat),
      HasLocalSupercuspidalSupport.{uL, uR, uL, max uL uV}
          (ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)) v hp
          (padicFieldAt v hp) (letI := (padicFieldAt v hp).algebra; AlgEquiv.refl) s ∧
        HasLocalSupercuspidalSupport.{uL, uR, uL, max uL uV}
          (ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S'.isoClass)) v hp
          (padicFieldAt v hp) (letI := (padicFieldAt v hp).algebra; AlgEquiv.refl) s := by
  classical
  subst hp
  let K := padicField v
  let T₀ := K.canonicalTopologicalData
  let := K.algebra
  let := T₀.topology
  let αF : K.Carrier ≃ₐ[Padic (residuePrime v)]
      (padicFieldAt v (rfl : residuePrime v = residuePrime v)).Carrier := AlgEquiv.refl
  obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{uL, uP} L r S P
  obtain ⟨Q', hQ'⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{uL, uQ} L r S' P'
  obtain ⟨eQ⟩ := CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_equiv
    P P' Q Q' v h (hQ v).1 (hQ' v).1
  let π₀ : SmoothRep.{0, uL, uL} ℂ (GeneralLinear (r + 1) K.Carrier) :=
    SmoothRep.of (Q.localComponent v).representation (Q.localComponent v).isSmooth_canonical
  let π := π₀.universeLift.{uV}
  let eπ := π₀.universeLiftEquiv.{uV}
  have hπI : π.IsIrreducible := (isIrreducible_iff_of_equiv eπ).mp (hQ v).1
  let g := GeneralLinear.fieldEquiv (r + 1) αF.toRingEquiv
    (continuous_algEquiv K (padicFieldAt v rfl) αF)
    (continuous_algEquiv (padicFieldAt v rfl) K αF.symm)
  have hg : g.toMonoidHom = MonoidHom.id (GeneralLinear (r + 1) K.Carrier) :=
    Matrix.GeneralLinearGroup.map_id
  have hAttach : S.isoClass.HasPadicLocalComponent.{uL, uL, uL, max uL uV}
      v rfl K αF π := by
    refine ⟨S, Q, rfl, ?_⟩
    change Nonempty (Representation.Equiv
      ((Q.localComponent v).representation.comp g.toMonoidHom) π.representation)
    simpa only [hg, MonoidHom.comp_id] using
      (show Nonempty (π₀.representation.Equiv π.representation) from ⟨eπ⟩)
  have hAttach' : S'.isoClass.HasPadicLocalComponent.{uL, uL, uL, max uL uV}
      v rfl K αF π := by
    refine ⟨S', Q', rfl, ?_⟩
    change Nonempty (Representation.Equiv
      ((Q'.localComponent v).representation.comp g.toMonoidHom) π.representation)
    simpa only [hg, MonoidHom.comp_id] using
      (show Nonempty ((Q'.localComponent v).representation.Equiv π.representation) from
        ⟨eQ.symm.trans eπ⟩)
  obtain ⟨s₀, hs₀⟩ := Aubert.SupportGrading.exists_isSupercuspidalSupport.{uL, uV} π hπI
  let s := s₀.map (supportDatumEquiv K).symm
  have hs : T₀.IsSupercuspidalSupport π (s.map (Correspondence.supercuspidalSupportDatum K)) := by
    have hlabels : s.map (Correspondence.supercuspidalSupportDatum K) = s₀ := by
      change (s₀.map (supportDatumEquiv K).symm).map (supportDatumEquiv K) = _
      rw [Multiset.map_map]
      calc
        _ = s₀.map id := Multiset.map_congr rfl fun d _ => (supportDatumEquiv K).apply_symm_apply d
        _ = s₀ := Multiset.map_id _
    rwa [hlabels]
  refine ⟨s, ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank S.isoClass,
      by simp [ofCuspidal], fun _ => π, fun _ => s,
      fun _ => hAttach.changeUniverse hπI, fun _ => hs,
      (Fin.sum_univ_one (fun _ : Fin 1 => s)).symm⟩,
    ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank S'.isoClass,
      by simp [ofCuspidal], fun _ => π, fun _ => s,
      fun _ => hAttach'.changeUniverse hπI, fun _ => hs,
      (Fin.sum_univ_one (fun _ : Fin 1 => s)).symm⟩⟩

end IsobaricData

end Field

section Transport

variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]

namespace CuspidalSpectralPresentation

variable {r : ℕ}

/-- Presentations pulled back along a ring isomorphism `e : K ≃+* L` have equivalent local
components at a finite place `v` of `K` when the original presentations have equivalent local
components at the corresponding place `finitePlaceEquiv e.symm v` of `L`. -/
theorem arithmeticComap_localComponent_equiv_of_equiv {S S' : CuspidalOperatorRealization L r}
    (P : CuspidalSpectralPresentation.{uL, uP} S)
    (P' : CuspidalSpectralPresentation.{uL, uQ} S') (e : K ≃+* L) (v : FinitePlace K)
    (h : Nonempty ((P.localComponent (finitePlaceEquiv e.symm v)).representation.Equiv
      (P'.localComponent (finitePlaceEquiv e.symm v)).representation)) :
    Nonempty (((P.arithmeticComap e).localComponent v).representation.Equiv
      ((P'.arithmeticComap e).localComponent v).representation) := by
  obtain ⟨f⟩ := h
  let φ := (localEquiv (r + 1) e.symm v).symm.toMonoidHom
  have β : ((P.arithmeticComap e).localFactor v).representation.Equiv
      ((P.arithmeticComap e).localComponent v).representation :=
    (P.arithmeticComap e).presentation.localComponentEquiv
      (P.arithmeticComap e).finiteSlice.nonzero v
  have β' : ((P'.arithmeticComap e).localFactor v).representation.Equiv
      ((P'.arithmeticComap e).localComponent v).representation :=
    (P'.arithmeticComap e).presentation.localComponentEquiv
      (P'.arithmeticComap e).finiteSlice.nonzero v
  have α : (P.localFactor (finitePlaceEquiv e.symm v)).representation.Equiv
      (P.localComponent (finitePlaceEquiv e.symm v)).representation :=
    P.presentation.localComponentEquiv P.finiteSlice.nonzero (finitePlaceEquiv e.symm v)
  have α' : (P'.localFactor (finitePlaceEquiv e.symm v)).representation.Equiv
      (P'.localComponent (finitePlaceEquiv e.symm v)).representation :=
    P'.presentation.localComponentEquiv P'.finiteSlice.nonzero (finitePlaceEquiv e.symm v)
  have hfac : ((P.arithmeticComap e).localFactor v).representation =
      (P.localFactor (finitePlaceEquiv e.symm v)).representation.comp φ := rfl
  have hfac' : ((P'.arithmeticComap e).localFactor v).representation =
      (P'.localFactor (finitePlaceEquiv e.symm v)).representation.comp φ := rfl
  have γ : ((P.arithmeticComap e).localFactor v).representation.Equiv
      ((P'.arithmeticComap e).localFactor v).representation := by
    rw [hfac, hfac']
    exact representationEquivComp (α.trans (f.trans α'.symm)) φ
  exact ⟨β.symm.trans (γ.trans β')⟩

end CuspidalSpectralPresentation

end Transport

end Langlands.Automorphic
