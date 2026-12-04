import Langlands.Representation.Unramified.ProductInducedSpectrum
import Langlands.Representation.Unramified.SphericalSpectrumUniquenessProof

/-!
# Standard Hecke scalars on subquotients of products of spherical blocks

Let `σ_1, …, σ_k` be smooth representations of `GL_(m_i + 1)(F)`, each a subquotient of the
unramified principal series of a tuple `z_i`, and let `π` be a smooth representation of
`GL_(r+1)(F)` which is a subquotient of the normalized induced representation
`i(σ_1, …, σ_k)` from the standard upper block parabolic. Then `π` is a subquotient of the
unramified principal series of a tuple whose multiset is `z_1 + ⋯ + z_k`, and every standard
spherical Hecke operator acts on the `GL_(r+1)(O_F)`-fixed vectors of `π` by the standard Hecke
scalar of that multiset. No irreducibility or admissibility is assumed of `π` or the `σ_i`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

open scoped BigOperators

namespace Langlands.Unramified.ProductInducedHecke

open Correspondence GeneralLinear Geometric

universe uF uV uW

/-- The spectrum of a product of blocks: for spectra `s_i` of the blocks `GL_(m_i + 1)` with
`∑ (m_i + 1) = r + 1`, the spectrum of `GL_(r+1)` whose multiset is `s_1 + ⋯ + s_k`. -/
def blockSpectrum {r k : ℕ} (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (s : ∀ i, Eigenvalues (m i + 1)) : Eigenvalues (r + 1) :=
  ⟨∑ i, (s i : Multiset ℂˣ), by
    rw [Multiset.card_sum]
    exact (Finset.sum_congr rfl fun i _ => (s i).2).trans hm⟩

@[simp] theorem coe_blockSpectrum {r k : ℕ} (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (s : ∀ i, Eigenvalues (m i + 1)) :
    (blockSpectrum m hm s : Multiset ℂˣ) = ∑ i, (s i : Multiset ℂˣ) :=
  rfl

section Induction

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- **Normalized product induction preserves factorwise subquotients.** If each `π_i` is a
subquotient of `ρ_i` (all smooth), then `i(π_1, …, π_k)` is a subquotient of
`i(ρ_1, …, ρ_k)`. -/
theorem isSubquotientOf_normalizedProductInduced {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {W : Fin B.length → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i))
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (W i))
    (hρ : letI := T.topology; ∀ i, IsSmooth (ρ i))
    (hπ : letI := T.topology; ∀ i, IsSmooth (π i))
    (h : ∀ i, IsSubquotientOf (ρ i) (π i)) :
    IsSubquotientOf (T.normalizedProductInduced B ρ) (T.normalizedProductInduced B π) := by
  let := T.topology
  choose U q hq using h
  let ι : ∀ i, (U i).toRepresentation.IntertwiningMap (ρ i) :=
    fun i => WeylBranchPieces.subtypeMap (U i)
  have hι : ∀ i, Function.Injective (ι i) := fun i => Subtype.val_injective
  have hU : ∀ i, IsSmooth (U i).toRepresentation := fun i =>
    isSmooth_of_injective (ι i) (hι i) (hρ i)
  let inducedInclusion := T.normalizedProductInducedMap B ι
  have hInclusion : Function.Injective inducedInclusion :=
    T.normalizedParabolicInducedMap_injective B (FiniteTensor.externalMap ι)
      (FiniteTensor.piTensorMap_injective (fun i => (ι i).toLinearMap) hι)
  let e := Classification.JuxtaposedShuffle.rangeEquivOfInjective inducedInclusion hInclusion
  let inducedQuotient := T.normalizedProductInducedMap B q
  have hQuotient : Function.Surjective inducedQuotient :=
    T.normalizedProductInducedMap_surjective B _ _ hU hπ q hq
  exact ⟨inducedInclusion.range, inducedQuotient.comp e.symm.toIntertwiningMap,
    hQuotient.comp e.symm.surjective⟩

end Induction

section Borel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- A scalar character with open kernel is smooth. -/
private theorem isSmooth_characterRepresentation {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) : IsSmooth (characterRepresentation χ) := by
  intro x
  refine ⟨⟨χ.ker, hχ⟩, ?_⟩
  intro k
  change (χ k.val : ℂ) • x = x
  rw [MonoidHom.mem_ker.mp k.property, Units.val_one, one_smul]

/-- The unramified character of `GL_1(F)` with uniformizer value `z`, as a smooth
representation on `ℂ`. -/
private def characterObject (z : ℂˣ) :
    letI := F.canonicalTopologicalData.topology
    SmoothRep.{0, uF, 0} ℂ (GeneralLinear 1 F.Carrier) :=
  letI := F.canonicalTopologicalData.topology
  SmoothRep.of (characterRepresentation (determinantQuasiCharacter F 1 (character F z)))
    (isSmooth_characterRepresentation _
      (F.canonicalTopologicalData.isOpen_ker_determinantUnramifiedCharacter 1 z))

/-- A shape of `GL_(r+1)` whose blocks all have size one is the Borel shape, after the
length cast; the induced representations of the same characters agree. -/
private theorem nonempty_borelCast_equiv (r L : ℕ) (hL : L = r + 1)
    (pos : ∀ _ : Fin L, 0 < 1) (sum : ∑ _ : Fin L, 1 = r + 1) (w : Fin L → ℂˣ) :
    letI := F.canonicalTopologicalData.topology
    Nonempty ((principalSeriesOfTuple F (fun q => w (Fin.cast hL.symm q))).Equiv
      (F.canonicalNormalizedProductInduced
        (⟨L, fun _ => 1, pos, sum⟩ : BlockShape (r + 1))
        (fun q => (characterObject F (w q)).representation))) := by
  let := F.canonicalTopologicalData.topology
  subst hL
  exact ⟨Representation.Equiv.refl _⟩

/-- Normalized product induction transports along an equality of shapes together with a
heterogeneous equality of the inducing families. -/
private theorem nonempty_equiv_of_shape_eq (T : F.TopologicalData) {n : ℕ} {B C : BlockShape n}
    (D : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (E : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size i) F.Carrier))
    (h : B = C) (hDE : HEq D E) :
    letI := T.topology
    Nonempty ((T.normalizedProductInduced B (fun i => (D i).representation)).Equiv
      (T.normalizedProductInduced C (fun i => (E i).representation))) := by
  let := T.topology
  subst h
  cases hDE
  exact ⟨Representation.Equiv.refl _⟩

/-- The multiset of a tuple is the sum of its singletons. -/
private theorem coe_ofTuple_eq_sum {n : ℕ} (z : Fin n → ℂˣ) :
    (Eigenvalues.ofTuple z : Multiset ℂˣ) = ∑ q, ({z q} : Multiset ℂˣ) := by
  change ((List.ofFn z : List ℂˣ) : Multiset ℂˣ) = _
  rw [← Fin.univ_val_map, Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using
    (Multiset.sum_map_singleton ((Finset.univ : Finset (Fin n)).val.map z)).symm

/-- **Induction in stages for unramified principal series.** The normalized induction
`i(i(χ_1), …, i(χ_k))` of unramified principal series is equivalent to the principal series
of the concatenated tuple, whose multiset is the sum of the multisets. -/
theorem exists_principalSeries_equiv_productInduced (r k : ℕ) (m : Fin k → ℕ)
    (hm : ∑ i, (m i + 1) = r + 1) (z : ∀ i, Fin (m i + 1) → ℂˣ) :
    ∃ Z : Fin (r + 1) → ℂˣ,
      (Eigenvalues.ofTuple Z : Multiset ℂˣ) = ∑ i, (Eigenvalues.ofTuple (z i) : Multiset ℂˣ) ∧
      Nonempty ((principalSeriesOfTuple F Z).Equiv
        (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
          (fun i => principalSeriesOfTuple F (z i)))) := by
  let T := F.canonicalTopologicalData
  let B : BlockShape (r + 1) := ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
  let S : BlockRefinement B := fun i => borelShape (m i)
  let := T.topology
  let C : ∀ i j, SmoothRep.{0, uF, 0} ℂ (GeneralLinear ((S i).size j) F.Carrier) :=
    fun i j => characterObject F (z i j)
  let e := B.flattenBlockEquiv S
  let w : Fin (B.flatten S).length → ℂˣ := fun q => z (e.symm q).1 (e.symm q).2
  have hL : (B.flatten S).length = r + 1 := hm
  refine ⟨fun q => w (Fin.cast hL.symm q), ?_, ?_⟩
  · rw [coe_ofTuple_eq_sum]
    calc ∑ q : Fin (r + 1), ({w (Fin.cast hL.symm q)} : Multiset ℂˣ)
        = ∑ q : Fin (B.flatten S).length, ({w q} : Multiset ℂˣ) :=
          Fintype.sum_equiv (finCongr hL.symm) _ _ fun _ => rfl
      _ = ∑ x : (i : Fin k) × Fin (m i + 1), ({z x.1 x.2} : Multiset ℂˣ) :=
          Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = ∑ i, ∑ j, ({z i j} : Multiset ℂˣ) :=
          Fintype.sum_sigma fun x : (i : Fin k) × Fin (m i + 1) => ({z x.1 x.2} : Multiset ℂˣ)
      _ = ∑ i, (Eigenvalues.ofTuple (z i) : Multiset ℂˣ) :=
          Finset.sum_congr rfl fun i _ => (coe_ofTuple_eq_sum (z i)).symm
  · let B' : BlockShape (r + 1) :=
      ⟨(B.flatten S).length, fun _ => 1, fun _ => Nat.one_pos, (B.flatten S).sum_eq⟩
    let eStages := Parabolic.flattenedProductInducedEquiv F T B S C
    have hFlatten := nonempty_equiv_of_shape_eq F T (B := B') (C := B.flatten S)
      (fun q => characterObject F (w q)) (Parabolic.flattenedSmoothFamily F T B S C) rfl HEq.rfl
    have hCast := nonempty_borelCast_equiv F r (B.flatten S).length hL
      (fun _ => Nat.one_pos) (B.flatten S).sum_eq w
    obtain ⟨eFlatten⟩ := hFlatten
    obtain ⟨eCast⟩ := hCast
    have eblock : ∀ i, (T.normalizedProductInduced (S i)
        (fun j => (C i j).representation)).Equiv (principalSeriesOfTuple F (z i)) :=
      fun i => Representation.Equiv.refl _
    exact ⟨((eCast.trans eFlatten).trans eStages).trans (T.normalizedProductInducedEquiv B eblock)⟩

end Borel

section Main

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local instance productHeckeFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance productHeckeFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance productHeckeFieldLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance productHeckeGeneralLinearTopology (n : ℕ) :
    TopologicalSpace (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopology n
local instance productHeckeGeneralLinearTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear n F.Carrier) := F.canonicalGeneralLinearTopologicalGroup n
local instance productHeckeGeneralLinearT2 (n : ℕ) : T2Space (GeneralLinear n F.Carrier) :=
  F.canonicalGeneralLinearT2Space n
local instance productHeckeGeneralLinearMeasurable (n : ℕ) :
    MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance productHeckeGeneralLinearBorel (n : ℕ) :
    BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

/-- **Subquotients of products of principal-series subquotients.** If each smooth `σ_i` is a
subquotient of the principal series of `z_i` and `π` is a subquotient of `i(σ_1, …, σ_k)`, then
`π` is a subquotient of the principal series of a tuple `Z` whose multiset is the sum of the
multisets of the `z_i`. -/
theorem exists_isSubquotientOf_principalSeries_of_productInduced
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (m i + 1) F.Carrier) (V i))
    (hσ : ∀ i, IsSmooth (σ i)) (z : ∀ i, Fin (m i + 1) → ℂˣ)
    (hz : ∀ i, IsSubquotientOf (principalSeriesOfTuple F (z i)) (σ i))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ σ)
      π) :
    ∃ Z : Fin (r + 1) → ℂˣ,
      (Eigenvalues.ofTuple Z : Multiset ℂˣ) = ∑ i, (Eigenvalues.ofTuple (z i) : Multiset ℂˣ) ∧
      IsSubquotientOf (principalSeriesOfTuple F Z) π := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := exists_principalSeries_equiv_productInduced F r k m hm z
  let T := F.canonicalTopologicalData
  let B : BlockShape (r + 1) := ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
  have hps : letI := T.topology; ∀ i, IsSmooth (principalSeriesOfTuple F (z i)) := fun i =>
    T.isSmooth_normalizedProductInduced (borelShape (m i)) _
  have hstep := isSubquotientOf_normalizedProductInduced T B
    (fun i => principalSeriesOfTuple F (z i)) σ hps hσ hz
  exact ⟨Z, hZ, WeylBranchPieces.IsSubquotient.of_equiv_left e
    (WeylBranchPieces.IsSubquotient.trans hstep hsub)⟩

/-- **Hecke scalars on subquotients of products of principal-series subquotients.** Under the
hypotheses of `exists_isSubquotientOf_principalSeries_of_productInduced`, let `t` be a spectrum
whose multiset is the sum of the multisets of the `z_i`. Every standard double-coset operator
acts on the `GL_(r+1)(O_F)`-fixed vectors of the smooth representation `π` by the standard Hecke
scalar of `t`. -/
theorem cornerAction_of_isSubquotientOf_productInduced
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (m i + 1) F.Carrier) (V i))
    (hσ : ∀ i, IsSmooth (σ i)) (z : ∀ i, Fin (m i + 1) → ℂˣ)
    (hz : ∀ i, IsSubquotientOf (principalSeriesOfTuple F (z i)) (σ i))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ σ)
      π)
    (t : Eigenvalues (r + 1))
    (ht : (t : Multiset ℂˣ) = ∑ i, (Eigenvalues.ofTuple (z i) : Multiset ℂˣ))
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F t i • (v : W) := by
  obtain ⟨Z, hZ, hZsub⟩ :=
    exists_isSubquotientOf_principalSeries_of_productInduced F r k m hm σ hσ z hz π hsub
  have htZ : t = Eigenvalues.ofTuple Z := Subtype.ext (ht.trans hZ.symm)
  rw [htZ]
  exact cornerAction_of_isSubquotientOf F π hπ hZsub i v

/-- **Hecke scalars on subquotients of products of spherical blocks.** Let `σ_i` be actual
irreducible admissible representations of `GL_(m_i + 1)(F)` with spherical spectra `s_i`, and
`π` a smooth subquotient of `i(σ_1, …, σ_k)`. Every standard double-coset operator acts on the
`GL_(r+1)(O_F)`-fixed vectors of `π` by the standard Hecke scalar of any spectrum `t` with
multiset `s_1 + ⋯ + s_k`. -/
theorem cornerAction_of_isSubquotientOf_productInduced_of_hasSphericalSpectrum
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (σ : ∀ i, AutomorphicObject.{uF, uV} F (m i).succPNat)
    (s : ∀ i, Eigenvalues (m i + 1))
    (hs : ∀ i, HasSphericalSpectrum F (σ i) (s i))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
        (fun i => (σ i).obj.representation))
      π)
    (t : Eigenvalues (r + 1)) (ht : (t : Multiset ℂˣ) = ∑ i, (s i : Multiset ℂˣ))
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F t i • (v : W) := by
  choose z hz hzc using hs
  refine cornerAction_of_isSubquotientOf_productInduced F r k m hm
    (fun i => (σ i).obj.representation) (fun i => (σ i).obj.isSmooth) z (fun i => (hzc i).2)
    π hπ hsub t ?_ i v
  rw [ht]
  exact Finset.sum_congr rfl fun i _ => by rw [hz i]

/-- The same, with the spectrum written as `blockSpectrum m hm s`. -/
theorem cornerAction_of_isSubquotientOf_productInduced_eq_blockSpectrum
    (r k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
    (σ : ∀ i, AutomorphicObject.{uF, uV} F (m i).succPNat)
    (s : ∀ i, Eigenvalues (m i + 1))
    (hs : ∀ i, HasSphericalSpectrum F (σ i) (s i))
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W) (hπ : IsSmooth π)
    (hsub : IsSubquotientOf
      (F.canonicalNormalizedProductInduced ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
        (fun i => (σ i).obj.representation))
      π)
    (i : Fin (r + 2)) (v : fixedVectors π (sphericalSubgroup F r)) :
    (Hecke.cornerAction (sphericalHaar F r) π hπ (sphericalOpenSubgroup F r)
        (sphericalOpenSubgroup_isCompact F r) (standardHeckeElement F r i) v : W) =
      standardHeckeScalar F (blockSpectrum m hm s) i • (v : W) :=
  cornerAction_of_isSubquotientOf_productInduced_of_hasSphericalSpectrum F r k m hm σ s hs π hπ
    hsub (blockSpectrum m hm s) (coe_blockSpectrum m hm s) i v

end Main

end Langlands.Unramified.ProductInducedHecke
