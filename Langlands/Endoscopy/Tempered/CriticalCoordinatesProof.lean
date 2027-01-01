import Langlands.Endoscopy.Tempered.CriticalCoordinatesStatement
import Langlands.Stabilization.Global.HeckeJointCharacters
import Langlands.Stabilization.Global.HeckeVisibility
import Langlands.Analysis.HilbertSumTransport
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Representation.Unramified.TwistedHeckeScalars

/-! # Standard spherical vectors for the normalized main action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical NumberField InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme Langlands.Analysis
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Spectral
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.Unramified Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.Global HeckeSpectrum

universe α β

namespace Coordinates

/-- Splitting off a commuting factor preserves the coset enumeration. -/
private theorem transport {G J : Type*} [Group G] [Group J] {S : Subgroup G} {C : Subgroup J}
    (inc : G →* J) (hC : ∀ g, inc g ∈ C ↔ g ∈ S)
    (hsplit : ∀ k ∈ C, ∃ b ∈ S, ∀ g, Commute ((inc b)⁻¹ * k) (inc g))
    {I : Type*} [Fintype I] {g : G} (d : I → G)
    (hd : ∀ a, ∃ b ∈ S, ∃ c ∈ S, d a = b * g * c)
    (hex : ∀ b ∈ S, ∃ a, (d a)⁻¹ * (b * g) ∈ S)
    (hsep : ∀ {a b}, (d a)⁻¹ * d b ∈ S → a = b) :
    Function.Injective (fun a => inc (d a)) ∧
    IsDoubleCosetTransversal C (inc g) (Finset.univ.image fun a => inc (d a)) := by
  constructor
  · intro a b h
    apply hsep
    apply (hC _).mp
    rw [map_mul, map_inv, show inc (d a) = inc (d b) from h, inv_mul_cancel]
    exact C.one_mem
  constructor
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, c, hc, he⟩ := hd a
    exact ⟨inc b, (hC b).mpr hb, inc c, (hC c).mpr hc, by rw [he, map_mul, map_mul]⟩
  intro k hk l hl
  obtain ⟨b, hb, hc⟩ := hsplit k hk
  obtain ⟨a, ha⟩ := hex b hb
  have hmem : (inc (d a))⁻¹ * (k * inc g * l) ∈ C := by
    have h := C.mul_mem ((hC _).mpr ha) (C.mul_mem (C.mul_mem (C.inv_mem ((hC _).mpr hb)) hk) hl)
    rw [map_mul, map_inv, map_mul, mul_assoc, ← mul_assoc (inc b * inc g),
      mul_assoc (inc b) (inc g), ← (hc g).eq, ← mul_assoc (inc b), mul_inv_cancel_left] at h
    exact h
  refine ⟨inc (d a), ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, hmem⟩, ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  have hu : u = a := by
    apply hsep
    apply (hC _).mp
    rw [map_mul, map_inv]
    have h := C.mul_mem hx' (C.inv_mem hmem)
    rwa [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (k * inc g * l), mul_inv_cancel,
      one_mul] at h
  rw [hu]

section Diagonals
open Correspondence MinusculeCosets
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {q : ℕ} [Fact q.Prime] (D : PadicField q) {r : ℕ}
  {J V : Type*} [Group J] [AddCommGroup V] [Module ℂ V]

local notation "G" => Matrix.GeneralLinearGroup (Fin (r + 1)) D.Carrier

/-- A scalar equation for local transversals gives the equation for the
standard spherical generator after removing the normalizing character. -/
private theorem diagonal (C : Subgroup J) (inc : G →* J)
    (hC : ∀ g, inc g ∈ C ↔ g ∈ sphericalSubgroup D r)
    (hsplit : ∀ k ∈ C, ∃ b ∈ sphericalSubgroup D r, ∀ g, Commute ((inc b)⁻¹ * k) (inc g))
    (ψ : J →* Circle) (hψ : ∀ k ∈ C, ψ k = 1)
    (σ : _root_.Representation ℂ G V)
    (v : fixedVectors (smoothPart σ) (sphericalSubgroup D r))
    (f : J → V) (hf : ∀ g, f (inc g) = (ψ (inc g) : ℂ) • σ g v.val.val)
    (c : J → ℂ) (hc : ∀ g s, IsDoubleCosetTransversal C g s → ∑ k ∈ s, f k = c g • v.val.val)
    (i : Fin (r + 2)) :
    c (inc (standardDiagonal D r i)) • v.val.val =
      (ψ (inc (standardDiagonal D r i)) : ℂ) •
        (Hecke.cornerAction (sphericalHaar D r) (smoothPart σ) (isSmooth_smoothPart σ)
          (sphericalOpenSubgroup D r) (sphericalOpenSubgroup_isCompact D r)
          (standardHeckeElement D r i) v).val.val := by
  let d : CosetIndex D.canonicalTopologicalData.ResidueField (r + 1) i.val → G :=
    labelledRep D.canonicalTopologicalData.uniformizerUnit (residueLift D)
  have hϖ := uniformizerUnit_isUniformizingElement D
  obtain ⟨hinj, ht⟩ := transport (g := standardDiagonal D r i) inc hC hsplit d (by
    intro a
    rw [standardDiagonal_eq_subsetTorus]
    exact labelledRep_mem_doubleCoset (residueLift_mem D) (card_initialSegment r i) a) (by
    intro b hb
    rw [standardDiagonal_eq_subsetTorus]
    exact exists_labelledRep hϖ (σ := residueLift D) (fun _ hz => exists_residueLift_lt_one D hz)
      (card_initialSegment r i) hb (one_mem _) (mul_one _).symm) (by
    intro a b h
    exact labelledRep_unique hϖ (fun _ _ h => residueLift_eq_of_lt_one D h) h
      (by rw [inv_mul_cancel]; exact one_mem _))
  rw [← hc _ _ ht, Finset.sum_image hinj.injOn]
  have he := congrArg (smoothVectors σ).subtype
    (standardHecke_cornerAction_eq_sum D (smoothPart σ) (isSmooth_smoothPart σ) i v)
  rw [map_sum] at he
  change _ = _ • (smoothVectors σ).subtype _
  rw [he, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hf, character_eq_of_isDoubleCosetTransversal hψ ht (Finset.mem_image.mpr ⟨a, ha, rfl⟩)]
  rfl

end Diagonals

attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType discreteHeckeLocalTopology
  discreteHeckeLocalTopologicalGroup discreteHeckeLocalMeasurable discreteHeckeLocalBorel
  discreteHeckeLocalHaar

/-- The diagonal scalars on one nonzero vector determine the entire
coordinate polynomial. -/
private theorem polynomial {K : Type} [Field K] [NumberField K] (w : FinitePlace K)
    {r : ℕ} {J V : Type*} [Group J] [AddCommGroup V] [Module ℂ V]
    (C : Subgroup J) (inc : FiniteLocalGL K (r + 1) w →* J)
    (hC : ∀ g, inc g ∈ C ↔ g ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField w) r)
    (hsplit : ∀ k ∈ C, ∃ b ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField w) r,
      ∀ g, Commute ((inc b)⁻¹ * k) (inc g))
    (ψ : J →* Circle) (hψ : ∀ k ∈ C, ψ k = 1) (a : ℂˣ)
    (ha : ∀ i, (ψ (inc (standardDiagonal (CompletionPadic.padicField w) r i)) : ℂ) =
      (a : ℂ) ^ i.val)
    (σ : _root_.Representation ℂ (FiniteLocalGL K (r + 1) w) V)
    (P : Submodule ℂ V) (y : V) (hy : y ∈ P) (hne : y ≠ 0)
    (hyK : ∀ k ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField w) r, σ k y = y)
    (f : J → V) (hf : ∀ g, f (inc g) = (ψ (inc g) : ℂ) • σ g y)
    (c : J → ℂ) (hc : ∀ g s, IsDoubleCosetTransversal C g s → ∑ k ∈ s, f k = c g • y)
    (t u : Eigenvalues (r + 1))
    (χ : SphericalHeckeAlgebra (CompletionPadic.padicField w) r →ₐ[ℂ] ℂ)
    (hχ : HasSphericalHeckeCharacterOn σ P χ)
    (ht : ∀ i, χ (standardHeckeElement (CompletionPadic.padicField w) r i) =
      standardHeckeScalar (CompletionPadic.padicField w) t i)
    (hu : ∀ i, c (inc (standardDiagonal (CompletionPadic.padicField w) r i)) =
      standardHeckeScalar (CompletionPadic.padicField w) u i) :
    satakeProduct 1 u = satakeProduct a t := by
  let D := CompletionPadic.padicField w
  let v : fixedVectors (smoothPart σ) (Correspondence.sphericalSubgroup D r) :=
    ⟨⟨y, ⟨sphericalOpenSubgroup D r, fun k => hyK k k.2⟩⟩,
      fun k => Subtype.ext (hyK k k.2)⟩
  have he : u = Eigenvalues.scale a t := by
    apply eq_of_standardHeckeScalar_eq D
    intro i
    rw [standardHeckeScalar_scale, ← hu, ← ht, ← ha]
    apply smul_left_injective ℂ hne
    simp only [mul_smul]
    have h := diagonal D C inc hC hsplit ψ hψ σ v f hf c hc i
    change _ = (ψ (inc (standardDiagonal D r i)) : ℂ) •
      (smoothSphericalHeckeAction σ (standardHeckeElement D r i) v).val.val at h
    rw [hχ.2 _ v hy] at h
    exact h
  rw [he]
  simp [satakeProduct, Eigenvalues.scale]

/-- Transport irreducibility through surjective change of group. -/
private theorem surj {G J V : Type*} [Group G] [Group J]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : G ≃* J)
    (σ : _root_.Representation ℂ J V) (P : Submodule ℂ V)
    (hp : IsIrreducibleSubrepresentation (σ.comp e.toMonoidHom) P) :
    IsIrreducibleSubrepresentation σ P := by
  refine ⟨hp.1, hp.2.1, ?_, fun Q hQ hcl hi => hp.2.2.2 Q hQ hcl fun g => hi (e g)⟩
  intro j
  obtain ⟨g, rfl⟩ := e.surjective j
  exact hp.2.2.1 g

/-- Choose a vector at a finite level. Enlarge the level until the
outside algebra is commutative and extract a local class at each good place. -/
private theorem vector {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {A : Type α} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {κ : Type β} (H : HeckeLevi X A κ) (L : AdelicLevels F X.G) (hl : L.L = X.U.K)
    (hsat : X.U.SatakeSurjective)
    (W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F X.G)))
    (hw : IsIrreducibleSubrepresentation H.B.action W) :
    ∃ (V : Finset (FinitePlace F)) (y : Lp ℂ 2 (canonicalMeasure F X.G)),
      y ∈ W ∧ y ≠ 0 ∧ (∀ k ∈ outside (G := X.G) X.U.K V, H.B.action k y = y) ∧
      (∀ k ∈ outside (G := X.G) X.U.K V, H.B.ξ k = 1) ∧
      ∀ p ∉ V, p ∉ X.U.bad → ∃ z : FrobeniusClass (X.U.L p).toMatrixLGroup,
        ∀ g s, IsDoubleCosetTransversal (X.U.K p).toSubgroup g s →
          (∑ k ∈ s.image (ofPlace F X.G (.inr p)), H.B.action k y) = X.U.eval p z g • y := by
  have hW := (isIrreducibleSubrepresentation_characterTwist_iff _ H.B.ξ W).mp hw
  obtain ⟨U, hU, y, hy, hy0, hfix⟩ := exists_fixed_openSubgroup H.inductionData.hG hW
  have hcompact (V) :
      IsCompact (outside (G := X.G) X.U.K V : Set (AdelicGroupPoints F X.G)) := by
    rw [← hl, ← L.away_eq]
    exact (L.away V).isCompact.image continuous_subtype_val
  obtain ⟨S, hS⟩ := (eventually_outside_subset X.U.K (hcompact X.V)
    (hU.preimage (finite F X.G).continuous)
    (show finite F X.G 1 ∈ U by rw [map_one]; exact U.one_mem)).exists
  obtain ⟨T, hT⟩ := OutsideAlgebra.exists_sphericalOff L H.inductionData.hG
  let V := S ∪ T
  have hξ : ∀ k ∈ outside (G := X.G) X.U.K V, H.B.ξ k = 1 :=
    fun k hk => H.B.normOne k (compactSubgroup_le_normOneSubgroup F X.G _ (hcompact V) hk)
  have hyK : ∀ k ∈ outside (G := X.G) X.U.K V, H.B.action k y = y := by
    apply (characterTwist_fixed_iff _ hξ y).mpr
    intro k hk
    have he : ofFinite F X.G (finite F X.G k) = k := by
      rw [ofFinite_eq_pair, ← hk.1, pair_projections]
    exact he ▸ hfix _ (hS (outside_antitone X.U.K Finset.subset_union_left hk))
  have hc := OutsideAlgebra.commutative L V
    (OutsideAlgebra.SphericalOff.mono _ hT Finset.subset_union_right)
  have hiso : ∀ g x z, ⟪H.B.action g x, H.B.action g z⟫_ℂ = ⟪x, z⟫_ℂ := by
    intro g x z
    let B : _ →ₗᵢ[ℂ] _ := ⟨H.B.action g, H.B.norm_action g⟩
    exact B.inner_map_map x z
  have hclosed : IsClosed (awayPoints F X.G V : Set (AdelicGroupPoints F X.G)) := by
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  let : LocallyCompactSpace (awayPoints F X.G V) := hclosed.locallyCompactSpace
  obtain ⟨χ, hχ⟩ := exists_awayCharacter (awayPoints F X.G V) Measure.haar (L.away V)
    H.B.action hiso (awayPoints_generates V) hc hw (by
      rw [L.away_eq, hl]
      exact ⟨y, hy, hy0, hyK⟩)
  have hs := (hasSphericalCharacter_iff_away _ (L.away V) H.B.action χ W).mpr hχ
  rw [L.away_eq, hl] at hs
  refine ⟨V, y, hy, hy0, hyK, hξ, ?_⟩
  intro p hp hg
  obtain ⟨z, hz⟩ := hsat p hg _ (X.U.local_spherical H.B.action H.B.norm_action hs hy hy0 hyK hp)
  refine ⟨z, fun g s ht => ?_⟩
  simp only [hz, atOnePlace_eq_ofPlace]
  exact hs _ (ofPlace_mem_away hp g) _ (X.U.transversal_ofPlace hp ht) y hy hyK

end Coordinates

attribute [local instance] discreteHeckeGeneralLinearIsAffine
  discreteHeckeGeneralLinearLocallyOfFiniteType

theorem criticalCoordinates : CriticalCoordinatesStatement.{α, β} := by
  intro F _ _ K _ _ _ _ r X _ _ A _ _ _ κ H std τ
  dsimp only
  rintro ⟨L, hl⟩ hsat e T hT hfac W hw
  let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
  let R := canonicalL2RightAction K G centralSplitTorusCharacter
    (isConnectedReductive_generalLinear K (Fin (r + 1)))
  let P := W.map T.toLinearEquiv.toLinearMap
  have hW := (isIrreducibleSubrepresentation_characterTwist_iff _ H.B.ξ W).mp hw
  have hP : IsIrreducibleSubrepresentation R P :=
    Coordinates.surj e R P (IsIrreducibleSubrepresentation.map_linearIsometryEquiv
      (σ := R.comp e.toMonoidHom) T hT hW)
  obtain ⟨V, y, hy, hy0, hyK, hξ, hz⟩ := Coordinates.vector H L hl hsat W hw
  refine ⟨P, V, y, hP, hy, hy0, hyK, ?_⟩
  have ho : ∀ᶠ p in cofinite, p ∉ V := V.finite_toSet.compl_mem_cofinite
  filter_upwards [hfac, ho] with p hlocal hp
  intro hg t ht
  obtain ⟨z, heig⟩ := hz p hp hg
  refine ⟨z, heig, ?_⟩
  intro w x hx
  obtain ⟨inc, hi, hC, hsplit, hdiag, hlift⟩ := hlocal hg w
  obtain ⟨u, hpoly, hu⟩ := hlift x
  obtain ⟨χ, hχ, hscalar⟩ := ht w
  rw [hx] at hu
  let ins := ofPlace F X.G (.inr p)
  let ψ := H.B.ξ.comp ins
  let f := fun k => T (H.B.action (ins k) y)
  let σ := canonicalL2LocalAction K r w.val
  have hψ : ∀ k ∈ (X.U.K p).toSubgroup, ψ k = 1 :=
    fun k hk => hξ _ (X.U.ofPlace_mem_outside hp hk)
  have hf (g) : f (inc g) = (ψ (inc g) : ℂ) • σ g (T y) := by
    dsimp only [f, ins, NormalizedDiscrete.Datum.action]
    rw [characterTwist_apply, map_smul, hT, hi]
    rfl
  have hfixed : ∀ k ∈ Correspondence.sphericalSubgroup (CompletionPadic.padicField w.val) r,
      σ k (T y) = T y := by
    intro k hk
    have he := hf k
    rw [hψ _ ((hC _).mpr hk), Circle.coe_one, one_smul] at he
    exact he.symm.trans (congrArg T (hyK _ (X.U.ofPlace_mem_outside hp ((hC _).mpr hk))))
  have hinj : Function.Injective ins := by
    intro b c h
    simpa only [ins, atPlace_ofPlace_same] using congrArg (atPlace F X.G (.inr p)) h
  have he (g s) (hs : IsDoubleCosetTransversal (X.U.K p).toSubgroup g s) :
      ∑ k ∈ s, f k = X.U.eval p z g • T y := by
    have h := congrArg T (heig g s hs)
    rw [Finset.sum_image hinj.injOn, map_sum, map_smul] at h
    exact h
  exact hpoly.trans (Coordinates.polynomial w.val (X.U.K p).toSubgroup inc hC hsplit ψ hψ
    (τ w.val) hdiag σ P (T y) ⟨y, hy, rfl⟩ (fun h => hy0 (T.injective (h.trans T.map_zero.symm)))
    hfixed f hf (X.U.eval p z) he (t w) u χ hχ hscalar hu)

end Langlands.Endoscopy.Tempered
