import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedBruhat
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # The local factors of the adelic Kazhdan–Patterson cover at finite places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open IsDedekindDomain KTheory NumberField
open GlobalClassFieldTheory.Reciprocity
open Matrix (SpecialLinearGroup)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section CoefficientChange

variable {F A B : Type u} [Field F] [CommGroup A] [CommGroup B] {r : ℕ}

/-- The determinant-twisted pullback commutes with a change of coefficients, evaluated on a
pair of elements. -/
theorem kpPullbackCocycle_apply_of_map
    (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
    (σ' : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) B)
    (H : Fˣ →* Fˣ →* A) (H' : Fˣ →* Fˣ →* B) (c : ℤ) (φ : A →* B)
    (hσ : ∀ g h, σ' (g, h) = φ (σ (g, h))) (hH : ∀ a b, H' a b = φ (H a b))
    (g h : GeneralLinear r F) :
    kpPullbackCocycle σ' H' c (g, h) = φ (kpPullbackCocycle σ H c (g, h)) := by
  change σ' (determinantEmbedding g, determinantEmbedding h) *
      H' (GeneralLinear.determinant g) (GeneralLinear.determinant h) ^ (c + 1) =
    φ (σ (determinantEmbedding g, determinantEmbedding h) *
      H (GeneralLinear.determinant g) (GeneralLinear.determinant h) ^ (c + 1))
  rw [hσ, hH, map_mul, map_zpow]

variable (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)} (s : J →* σ.Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (σ' : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) B) (H' : Fˣ →* Fˣ →* B) (φ : A →* B)
  (hσ : ∀ g h, σ' (g, h) = φ (σ (g, h))) (hH : ∀ a b, H' a b = φ (H a b))

/-- The level cochain, pulled back to the linear group and carried along a coefficient
homomorphism `φ`, maps the determinant-twisted pullback of the level-normalized cocycle to the
determinant-twisted pullback of any cocycle `σ'` whose values are the images under `φ` of those
of `σ`, with determinant pairing `H'` the image of `H`. -/
def kpLevelCoefficientMapData :
    NormalizedTwoCocycle.MapData (kpPullbackCocycle (σ.levelNormalizedCocycle s) H c)
      (kpPullbackCocycle σ' H' c) φ (MonoidHom.id (GeneralLinear r F)) where
  cochain g := φ (σ.levelCochain s (determinantEmbedding g))
  equivariant _ _ := rfl
  compatible g h := by
    have hcomp := congrArg φ ((kpLevelNormalizationMapData σ s H c).compatible g h)
    change φ (kpPullbackCocycle (σ.levelNormalizedCocycle s) H c (g, h) *
        σ.levelCochain s (determinantEmbedding (g * h))) =
      φ (σ.levelCochain s (determinantEmbedding g) * σ.levelCochain s (determinantEmbedding h) *
        kpPullbackCocycle σ H c (g, h)) at hcomp
    change φ (kpPullbackCocycle (σ.levelNormalizedCocycle s) H c (g, h)) *
        φ (σ.levelCochain s (determinantEmbedding (g * h))) =
      φ (σ.levelCochain s (determinantEmbedding g)) * φ (σ.levelCochain s (determinantEmbedding h)) *
        kpPullbackCocycle σ' H' c (g, h)
    rw [kpPullbackCocycle_apply_of_map σ σ' H H' c φ hσ hH, ← map_mul, ← map_mul, ← map_mul,
      hcomp]

end CoefficientChange

section SteinbergLevel

variable {F A B : Type u} [Field F] [CommGroup A] [CommGroup B] {r : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
  (s : J →* (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).Extension)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (φ : A ≃* B) (H' : Fˣ →* Fˣ →* B)
  (hH : ∀ a b, H' a b = φ (H a b)) (n : ℕ) (hn : (n : F) ≠ 0) (hB : ∀ b : B, b ^ n = 1)

/-- **Level-normalized Steinberg covers in Kazhdan–Patterson coordinates.** The determinant-twisted
pullback of the level-normalized Steinberg pushout with coefficients in `A` is isomorphic, over the
coefficient isomorphism `φ` and the identity of the linear group, to the Kazhdan–Patterson cocycle
with the normalized Bruhat section of the pushout along `φ ∘ ρ`, with determinant pairing `H'`
the image of `H`. -/
def kpSteinbergLevelCoverEquiv :
    (kpPullbackCocycle
        ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s) H c).Extension ≃*
      (steinbergKPCocycle (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ) n hn hB H' c).Extension :=
  ((kpLevelCoefficientMapData (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) s H c
      (steinbergPushoutCocycle (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ)) H'
      φ.toMonoidHom (fun _ _ => rfl) hH).toMulEquiv φ.bijective Function.bijective_id).trans
    (steinbergKPCocycle_equiv (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ) n hn hB H' c).symm

/-- The equivalence carries a central element `a` to the central element `φ a`. -/
theorem kpSteinbergLevelCoverEquiv_inl (a : A) :
    kpSteinbergLevelCoverEquiv hc ρ s H c φ H' hH n hn hB (inl _ a) = inl _ (φ a) := by
  let m₁ := kpLevelCoefficientMapData (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ) s
    H c (steinbergPushoutCocycle (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ)) H'
    φ.toMonoidHom (fun _ _ => rfl) hH
  let m₂ := steinbergKPCocycleMapData (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ) n hn hB
    H' c
  have h₁ : m₁.toMonoidHom (inl _ a) = inl _ (φ a) := m₁.toMonoidHom_inl a
  have h₂ : m₂.toMonoidHom (inl _ (φ a)) = inl _ (φ a) := m₂.toMonoidHom_inl (φ a)
  rw [kpSteinbergLevelCoverEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
  exact h₁.trans h₂.symm

/-- The equivalence lies over the identity of the linear group. -/
theorem kpSteinbergLevelCoverEquiv_right
    (x : (kpPullbackCocycle
        ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).levelNormalizedCocycle s) H c).Extension) :
    (kpSteinbergLevelCoverEquiv hc ρ s H c φ H' hH n hn hB x).right = x.right := by
  rw [kpSteinbergLevelCoverEquiv, MulEquiv.trans_apply]
  exact congrArg NormalizedTwoCocycle.Extension.right
    ((steinbergKPCocycle_equiv (r := r) (F := F) (A := B) hc (φ.toMonoidHom.comp ρ) n hn hB
      H' c).apply_symm_apply _)

/-- The Steinberg hypothesis of the local theory survives the change of coefficients: if `ρ` sends
each torus defect to the inverse of `H`, then `φ ∘ ρ` sends it to the inverse of `H'`. -/
theorem steinbergKernelCharacter_defect_of_map {F A B : Type u} [Field F] [CommGroup A] [CommGroup B]
    {r : ℕ} (ρ : (typeASteinbergProjection r F).ker →* A) (H : Fˣ →* Fˣ →* A)
    (H' : Fˣ →* Fˣ →* B) (φ : A ≃* B) (hH : ∀ a b, H' a b = φ (H a b))
    (hcoeff : ∀ (α : TypeARoot (r + 1)) (a b : Fˣ), ρ (typeASteinbergDefect α a b) = (H a b)⁻¹)
    (α : TypeARoot (r + 1)) (a b : Fˣ) :
    (φ.toMonoidHom.comp ρ) (typeASteinbergDefect α a b) = H'⁻¹ a b := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcoeff, map_inv, ← hH]
  rfl

end SteinbergLevel

section FinitePlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))

/-- The isomorphism of the `n`-th roots of unity of `K` with those of its completion at the
finite place `v`, induced by the completion embedding. -/
abbrev kpFinitePlaceCoefficientEquiv :
    rootsOfUnity n K ≃* rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion :=
  rootsOfUnityEquivOfRingHom (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion) hζ

/-- The integer `n` is nonzero in the completion of a number field at a finite place. -/
theorem kpFinitePlace_natCast_ne_zero :
    ((n : ℕ) : (HeightOneSpectrum.adicAbv K v).Completion) ≠ 0 := by
  rw [← map_natCast (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))

omit [NeZero n] in
/-- Every `n`-th root of unity of the completion has exponent dividing `n`. -/
theorem kpFinitePlace_rootsOfUnity_pow
    (a : rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : (HeightOneSpectrum.adicAbv K v).Completionˣ)).mp a.property)

/-- The arithmetic Hilbert norm-residue pairing of the completion of `K` at the finite place `v`,
with values in the `n`-th roots of unity of the completion. -/
def kpFinitePlaceArithmeticPairing :
    (HeightOneSpectrum.adicAbv K v).Completionˣ →* (HeightOneSpectrum.adicAbv K v).Completionˣ →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion :=
  hilbertNormResiduePairing (primitiveRoots_finitePlaceCompletion_nonempty hζ v)

/-- The arithmetic place pairing at a finite place is carried by the completion embedding to the
arithmetic Hilbert norm-residue pairing of the completion. -/
theorem kpNumberFieldPlacePairing_finite (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    kpFinitePlaceArithmeticPairing hζ v a b =
      kpFinitePlaceCoefficientEquiv hζ v (kpNumberFieldPlacePairing hζ (.inl v) a b) := by
  unfold kpFinitePlaceArithmeticPairing
  change _ = rootsOfUnityEquivOfRingHom _ hζ ((rootsOfUnityEquivOfRingHom _ hζ).symm _)
  rw [MulEquiv.apply_symm_apply]
  exact hilbertNormResiduePairing_apply _ a b

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

/-- The character of the Steinberg kernel at the finite place `v`, with values carried to the
roots of unity of the completion. -/
def kpFinitePlaceKernelCharacter :
    (typeASteinbergProjection r (HeightOneSpectrum.adicAbv K v).Completion).ker →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion :=
  (kpFinitePlaceCoefficientEquiv hζ v).toMonoidHom.comp (ρ (.inl v))

/-- The cocycle `steinbergKPCocycle` of the local theory on the completion at the finite place
`v`, with the arithmetic Hilbert norm-residue pairing, the centrality proof `hc (.inl v)` and the
supplied kernel homomorphism `ρ (.inl v)` carried to the roots of unity of the completion; it uses
`hc` and `ρ` only at `v`. When `ρ (.inl v)` sends each torus defect to the inverse of the
arithmetic place pairing at `v`, it is the arithmetic-convention Kazhdan–Patterson construction,
with the arithmetic Hilbert symbol in place of the symbol of the references. That variant can
differ from the cover of the references with its prescribed central inclusion, which is
`WeilHilbertSymbol.kpFinitePlaceLocalCocycle` under the corresponding premise; in degree two the
two symbols agree, and for the same supplied data so do the two constructions. The definition
does not assume the premise. -/
def kpFinitePlaceLocalCocycle :
    CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion)
      (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  steinbergKPCocycle (F := (HeightOneSpectrum.adicAbv K v).Completion) (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ) n (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (kpFinitePlaceArithmeticPairing hζ v) c

/-- **The local factor of the adelic cocycle data at a finite place.** The factor at the finite
place `v` of `kpNumberFieldAdelicCocycleData` with the arithmetic pairings, built from the
supplied centrality proofs, kernel homomorphisms, levels and splittings, is isomorphic to
`kpFinitePlaceLocalCocycle`, which uses only the centrality proof and the kernel homomorphism at
`v`. The isomorphism lies over the isomorphism of roots of unity induced by the completion
embedding and the identity of the linear group; the levels and the splitting at `v` determine the
level normalization of its source and its change of coordinates. When `ρ (.inl v)` sends each
torus defect to the inverse of the arithmetic place pairing at `v`, both sides are the
arithmetic-convention Kazhdan–Patterson construction at `v`, which can differ from the cover of
the references with its prescribed central inclusion (in degree two they agree for the same
supplied data); the isomorphism itself does not use that premise. -/
def kpFinitePlaceCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inl v)).Extension ≃*
      (kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension :=
  kpSteinbergLevelCoverEquiv (F := (HeightOneSpectrum.adicAbv K v).Completion) (hc (.inl v))
    (ρ (.inl v)) (s (.inl v)) (kpNumberFieldPlacePairing hζ (.inl v)) c
    (kpFinitePlaceCoefficientEquiv hζ v) (kpFinitePlaceArithmeticPairing hζ v)
    (kpNumberFieldPlacePairing_finite hζ v) n (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v)

/-- The adelic-local equivalence carries the central element `a` of the factor at `v` to the central
element given by the image of `a` in the roots of unity of the completion. -/
theorem kpFinitePlaceCoverEquiv_inl (a : rootsOfUnity n K) :
    kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs (inl _ a) =
      inl _ (kpFinitePlaceCoefficientEquiv hζ v a) :=
  kpSteinbergLevelCoverEquiv_inl _ _ _ _ _ _ _ _ _ _ _ a

/-- The adelic-local equivalence lies over the identity of the linear group of the completion. -/
theorem kpFinitePlaceCoverEquiv_right
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inl v)).Extension) :
    (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs x).right = x.right :=
  kpSteinbergLevelCoverEquiv_right _ _ _ _ _ _ _ _ _ _ _ x

/-- The kernel character at `v` satisfies the Steinberg hypothesis of the local theory for the
arithmetic Hilbert norm-residue pairing of the completion, when the supplied kernel homomorphisms
send each torus defect to the inverse of the arithmetic place pairing. That premise `hcoeff` is a
hypothesis of this lemma, not part of the adelic data; the lemma uses only its instance at `v`,
transports it to the completion and does not construct kernel homomorphisms satisfying it. -/
theorem kpFinitePlaceKernelCharacter_defect
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (α : TypeARoot (r + 1)) (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    kpFinitePlaceKernelCharacter hζ v ρ (typeASteinbergDefect α a b) =
      (kpFinitePlaceArithmeticPairing hζ v)⁻¹ a b := by
  have key := steinbergKernelCharacter_defect_of_map (F := (HeightOneSpectrum.adicAbv K v).Completion)
    (ρ (.inl v)) (kpNumberFieldPlacePairing hζ (.inl v)) (kpFinitePlaceArithmeticPairing hζ v)
    (kpFinitePlaceCoefficientEquiv hζ v) (kpNumberFieldPlacePairing_finite hζ v)
    (fun α a b => hcoeff (.inl v) α a b) α a b
  exact key

end FinitePlace

namespace WeilHilbertSymbol

section FinitePlace

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K))

/-- The Hilbert pairing of the Kazhdan–Patterson references on the completion at the finite
place `v`: the inverse of the arithmetic Hilbert norm-residue pairing. -/
def kpFinitePlaceHilbertPairing :
    (HeightOneSpectrum.adicAbv K v).Completionˣ →* (HeightOneSpectrum.adicAbv K v).Completionˣ →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion :=
  (kpFinitePlaceArithmeticPairing hζ v)⁻¹

/-- The place pairing of the Kazhdan–Patterson references at a finite place is carried by the
completion embedding to the inverse of the arithmetic Hilbert norm-residue pairing of the
completion. -/
theorem kpNumberFieldPlacePairing_finite (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    kpFinitePlaceHilbertPairing hζ v a b =
      kpFinitePlaceCoefficientEquiv hζ v (kpNumberFieldPlacePairing hζ (.inl v) a b) := by
  rw [kpFinitePlaceHilbertPairing, MonoidHom.inv_apply, MonoidHom.inv_apply,
    KazhdanPatterson.kpNumberFieldPlacePairing_finite]
  change _ = kpFinitePlaceCoefficientEquiv hζ v (_⁻¹)
  rw [map_inv]
  rfl

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

/-- The cocycle `steinbergKPCocycle` of the local theory on the completion at the finite place
`v`, with the inverse of the arithmetic Hilbert norm-residue pairing, the centrality proof
`hc (.inl v)` and the supplied kernel homomorphism `ρ (.inl v)` carried to the roots of unity of
the completion; it uses `hc` and `ρ` only at `v`. When `ρ (.inl v)` sends each torus defect to the
inverse of the place pairing of the references at `v`, it is the local Kazhdan–Patterson cover with
the roots of unity of the completion as its central subgroup. The definition does not assume this
premise. -/
def kpFinitePlaceLocalCocycle :
    CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion)
      (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  steinbergKPCocycle (F := (HeightOneSpectrum.adicAbv K v).Completion) (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ) n (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (kpFinitePlaceHilbertPairing hζ v) c

/-- **The local factor of the adelic cocycle data at a finite place, in the convention of
Kazhdan–Patterson.** The factor at the finite place `v` of `kpNumberFieldAdelicCocycleData`
with the place pairings of the references, built from the supplied centrality proofs, kernel
homomorphisms, levels and splittings, is isomorphic to `kpFinitePlaceLocalCocycle`, which uses only
the centrality proof and the kernel homomorphism at `v` and the inverse arithmetic pairing. The
isomorphism lies over the isomorphism of roots of unity induced by the completion embedding and the
identity of the linear group; the levels and the splitting at `v` determine the level
normalization of its source and its change of coordinates. When `ρ (.inl v)` sends each torus
defect to the inverse of the place pairing of the references at `v`, it identifies the factor at `v`
with the local cover of the references; the isomorphism itself does not use that premise. -/
def kpFinitePlaceCoverEquiv :
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inl v)).Extension ≃*
      (kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension :=
  kpSteinbergLevelCoverEquiv (F := (HeightOneSpectrum.adicAbv K v).Completion) (hc (.inl v))
    (ρ (.inl v)) (s (.inl v)) (kpNumberFieldPlacePairing hζ (.inl v)) c
    (kpFinitePlaceCoefficientEquiv hζ v)
    (kpFinitePlaceHilbertPairing hζ v) (kpNumberFieldPlacePairing_finite hζ v) n
    (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v)

/-- The equivalence carries the central element `a` to its image in the roots of unity of the
completion. -/
theorem kpFinitePlaceCoverEquiv_inl (a : rootsOfUnity n K) :
    kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs (inl _ a) =
      inl _ (kpFinitePlaceCoefficientEquiv hζ v a) :=
  kpSteinbergLevelCoverEquiv_inl _ _ _ _ _ _ _ _ _ _ _ a

/-- The equivalence lies over the identity of the linear group of the completion. -/
theorem kpFinitePlaceCoverEquiv_right
    (x : ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle (.inl v)).Extension) :
    (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs x).right = x.right :=
  kpSteinbergLevelCoverEquiv_right _ _ _ _ _ _ _ _ _ _ _ x

/-- The kernel character at `v` satisfies the Steinberg hypothesis of the local theory for the
inverse arithmetic pairing of the completion, when the supplied kernel homomorphisms send each
torus defect to the inverse of the place pairing of the references. That premise `hcoeff` is a
hypothesis of this lemma, not part of the adelic data; the lemma uses only its instance at `v`,
transports it to the completion and does not construct kernel homomorphisms satisfying it. -/
theorem kpFinitePlaceKernelCharacter_defect
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ), ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (α : TypeARoot (r + 1)) (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    kpFinitePlaceKernelCharacter hζ v ρ (typeASteinbergDefect α a b) =
      (kpFinitePlaceHilbertPairing hζ v)⁻¹ a b := by
  have key := steinbergKernelCharacter_defect_of_map (F := (HeightOneSpectrum.adicAbv K v).Completion)
    (ρ (.inl v)) (kpNumberFieldPlacePairing hζ (.inl v))
    (kpFinitePlaceHilbertPairing hζ v)
    (kpFinitePlaceCoefficientEquiv hζ v) (kpNumberFieldPlacePairing_finite hζ v)
    (fun α a b => hcoeff (.inl v) α a b) α a b
  exact key

end FinitePlace

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
