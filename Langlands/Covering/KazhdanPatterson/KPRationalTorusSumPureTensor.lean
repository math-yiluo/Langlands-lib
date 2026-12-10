import Langlands.Covering.KazhdanPatterson.KPStarSectionDomination
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof

/-!
# The sum over the rational torus of an induced pure tensor

Kazhdan and Patterson (§II.1, printed p. 109) pass from a function `f ∈ 𝓕_*(ω')` induced from a
quasicharacter `ω'` of `H̃_{*,𝔸}` to the function `f₀(g) = ∑_t f(σ(t) g)` of `𝓕₀(ω)`, the sum
running over the rational diagonal torus modulo `H*_{n,k} Z*_k`; in §II.2 (printed p. 118) this
map `𝓕_*(ω') → 𝓕₀(ω)` is the map `J` through which the residue `f ↦ θ(f₀)` is considered.

* `tsum_rationalTorus_mem_kpEisensteinSections`: if near every point only finitely many classes
  `t` have `f(σ(t) x) ≠ 0`, the sum lies in `𝓕₀(ω)`; near every point it is a finite sum of left
  translates of `f`.
* `WeilHilbertSymbol.exists_finite_rationalTorus_support_of_pureTensor`: for the number field
  cover of Kazhdan and Patterson and a pure tensor whose factors are normalized spherical vectors
  outside a finite set of places, the contributing classes near a point lie in a finite set. The
  power Selmer conditions of `WeilHilbertSymbol.mem_powerSelmer_of_pureTensor_ne_zero` hold on a
  neighbourhood of the point, and the corresponding classes are finite in number
  (`finite_image_mk_torusScalarPowerSubgroup`).
* `WeilHilbertSymbol.tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`: the sum of an
  induced pure tensor, equal to `1` on the lifted levels and right invariant under the lifted
  levels away from a finite set of places, lies in `𝓕₀(ω)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField IsDedekindDomain Langlands.Global.Arithmetic.IdeleSUnits
open NormalizedTwoCocycle.Extension (projection inl)
open Filter _root_.Topology
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)

attribute [local instance] trivialCoefficientAction

universe u w

section Sum

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ} {σ : RationalGL K r →* D.cocycle.Extension}

/-- If near `g₀` the classes `t` with `f(σ(t) x) ≠ 0` lie in a finite set `Q₀`, then near `g₀` the
sum over the rational torus is the finite sum over `Q₀`. -/
theorem eventually_tsum_rationalTorus_eq_sum [TopologicalSpace D.cocycle.Extension]
    {f : D.cocycle.Extension → ℂ} {g₀ : D.cocycle.Extension}
    {Q₀ : Set ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ)} (hQ₀ : Q₀.Finite)
    (hloc : ∀ᶠ x in 𝓝 g₀, ∀ t : Fin r → Kˣ,
      f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) ≠ 0 →
        (QuotientGroup.mk t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ) ∈ Q₀) :
    ∀ᶠ x in 𝓝 g₀, ∑' q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) =
      ∑ q ∈ hQ₀.toFinset,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) := by
  filter_upwards [hloc] with x hx
  refine tsum_eq_sum fun q hq => ?_
  by_contra hne
  apply hq
  rw [Set.Finite.mem_toFinset]
  have h := hx _ hne
  rwa [QuotientGroup.out_eq'] at h

variable (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {Hs : Subgroup D.cocycle.Extension}
  (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D)) {ω' : Hs →* ℂˣ}

include hσ in
/-- A function transforming under `H_s` by `ω' δ_B^{1/2}`, with `ω'` trivial at the images of
rational diagonal matrices, is left invariant under the images `σ(t) ∈ H_s` of rational diagonal
matrices. -/
theorem apply_rationalTorus_mul_eq_of_mem {f : D.cocycle.Extension → ℂ}
    (hlaw : ∀ (m : Hs) (e : D.cocycle.Extension),
      f (m * e) = (ω' m : ℂ) *
        (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨m, hB m.2⟩ : ℂ) * f e)
    (hω' : ∀ (t : Fin r → Kˣ) (h : Hs),
      (h : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) →
        ω' h = 1)
    {t : Fin r → Kˣ} (ht : σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ Hs)
    (e : D.cocycle.Extension) :
    f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * e) = f e := by
  have h := hlaw ⟨_, ht⟩ e
  rw [hω' t ⟨_, ht⟩ rfl, borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)] at h
  simpa using h

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)

include hσ in
/-- **The sum over the rational torus of a locally finite section.** Let `f ∈ 𝓕_*(ω')` be
induced from a quasicharacter `ω'` of `H_s ⊇ H̃_{n,𝔸} Z̃_𝔸` as in `IsKPStarCharacter`, and suppose
that `H̃_{n,𝔸} Z̃_𝔸` commutes with the images of the rational diagonal matrices. If near every
point the classes `t` of rational diagonal matrices modulo `kpRationalPowerCenterTorus` with
`f(σ(t) x) ≠ 0` lie in a finite set, then `g ↦ ∑_t f(σ(t) g)` lies in `𝓕₀(ω)`. -/
theorem tsum_rationalTorus_mem_kpEisensteinSections (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (hc : kpPowerCenterPreimage D c ≤ Hs) (hω' : IsKPStarCharacter D c σ Hs hc ω ω')
    (hcent : ∀ m ∈ kpPowerCenterPreimage D c, ∀ t : Fin r → Kˣ,
      m * σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) =
        σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m)
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Hs hB ω'))
    (hloc : letI := D.adelicTopology
      ∀ g₀ : D.cocycle.Extension,
        ∃ Q₀ : Set ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ), Q₀.Finite ∧
          ∀ᶠ x in 𝓝 g₀, ∀ t : Fin r → Kˣ,
            f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) ≠ 0 →
              (QuotientGroup.mk t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ) ∈ Q₀) :
    (fun g => ∑' q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g)) ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hfc, hfs, hfl, hlaw, hunip⟩ := hf
  have hsum (g₀ : D.cocycle.Extension) :
      ∃ s : Finset ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ), ∀ᶠ x in 𝓝 g₀,
        ∑' q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
            f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) =
          ∑ q ∈ s, f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) := by
    obtain ⟨Q₀, hQ₀, h⟩ := hloc g₀
    exact ⟨hQ₀.toFinset, eventually_tsum_rationalTorus_eq_sum hQ₀ h⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- continuity: near every point a finite sum of left translates of `f`
    refine continuous_iff_continuousAt.mpr fun g₀ => ?_
    obtain ⟨s, hs⟩ := hsum g₀
    have hcont : Continuous fun x : D.cocycle.Extension =>
        ∑ q ∈ s, f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) :=
      continuous_finsetSum _ fun q _ => hfc.comp (continuous_const.mul continuous_id)
    exact hcont.continuousAt.congr (hs.mono fun x hx => hx.symm)
  · -- smoothness in the archimedean directions: the sum of the slices of the translates
    intro e
    obtain ⟨s, hs⟩ := hsum e
    have hslice (q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ) :
        ∃ h : ArchimedeanGL.SmoothFunctions K r, IsArchimedeanSlice
          (kpNumberFieldAdelicProjection D) f
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * e) h.val :=
      hfs _
    choose h hh using hslice
    refine ⟨∑ q ∈ s, h q, ?_⟩
    have hte : Tendsto (fun y : D.cocycle.Extension => e * y) (𝓝 1) (𝓝 e) := by
      have h' : Tendsto (fun y : D.cocycle.Extension => e * y) (𝓝 1) (𝓝 (e * 1)) :=
        tendsto_const_nhds.mul tendsto_id
      rwa [mul_one] at h'
    have hall : ∀ᶠ y in 𝓝 (1 : D.cocycle.Extension), ∀ q ∈ s, ∀ x : InfiniteAdelicGL K r,
        kpNumberFieldAdelicProjection D y = AdelicGL.ofInfinite K r x →
          f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * e * y) =
            (h q).val x :=
      (Filter.eventually_all_finset s).mpr fun q _ => hh q
    unfold IsArchimedeanSlice
    filter_upwards [hte.eventually hs, hall] with y hy1 hy2 x hx
    rw [hy1, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← mul_assoc]
    exact hy2 q hq x hx
  · -- finite level
    unfold HasFiniteLevel at hfl ⊢
    filter_upwards [hfl] with y hy h1 e
    exact tsum_congr fun q => by rw [← mul_assoc, hy h1]
  · -- the law under `H̃_{n,𝔸} Z̃_𝔸`
    intro m e
    dsimp only
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [← mul_assoc, ← hcent m m.2, mul_assoc, hlaw ⟨m, hc m.2⟩, hω'.2.1 m]
  · -- invariance under the lifts of the unipotent radicals
    intro a b hab x e
    dsimp only
    refine tsum_congr fun q => ?_
    obtain ⟨t, ht⟩ := rational_mem_kpAdelicTorusPreimage D σ hσ (Quotient.out q)
    have hconj := UnipotentLiftFamily.mul_lift_mul_inv
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
      (fun z hz y => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz]
        exact (Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center z.left) y).symm)
      (Nat.pos_of_ne_zero (NeZero.ne n))
      (fun z hz => by
        rw [(kpNumberFieldAdelicProjection_eq_one_iff D z).mp hz, ← map_pow, hA, map_one])
      hab ht.symm x
    rw [show σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) *
        ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift hab x * e) =
        σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) *
          (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift hab x *
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)))⁻¹ *
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * e) by group,
      hconj, hunip]
  · -- invariance under the rational diagonal torus
    intro s e
    dsimp only
    have hF : ∀ a : Fin r → Kˣ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K
            (Quotient.out (QuotientGroup.mk a : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ))) *
          e) = f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K a) * e) := fun a => by
      obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (kpRationalPowerCenterTorus D c σ) a
      have hzH : σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (z : Fin r → Kˣ)) ∈ Hs :=
        hc z.2
      rw [hz, mul_comm, map_mul, map_mul, mul_assoc]
      exact apply_rationalTorus_mul_eq_of_mem hσ hB hlaw hω'.2.2 hzH _
    have hq : ∀ q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
        (Equiv.mulRight (QuotientGroup.mk s : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ)) q =
          QuotientGroup.mk (Quotient.out q * s) := fun q => by
      rw [Equiv.coe_mulRight, QuotientGroup.mk_mul, QuotientGroup.out_eq']
    calc _ = ∑' q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
          f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out
            ((Equiv.mulRight (QuotientGroup.mk s :
              (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ)) q))) * e) :=
          tsum_congr fun q => by rw [hq, hF, map_mul, map_mul, mul_assoc]
      _ = _ := (Equiv.mulRight (QuotientGroup.mk s :
          (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ)).tsum_eq
          (fun q => f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * e))

end Sum

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- **Local finiteness of the contributing rational torus classes.** For `f` a pure tensor as in
`mem_powerSelmer_of_finprod_ne_zero` and a point `g₀` of the adelic cover, the classes modulo
`kpRationalPowerCenterTorus` of the rational tuples `t` with `f(σ(t) x) ≠ 0` for `x` near `g₀` lie
in a finite set. -/
theorem exists_finite_rationalTorus_support_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D₀ H) (χ : ∀ v, H v →* ℂˣ)
    (S : Finset (NumberFieldPlace K))
    (htame : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLH : ∀ v ∉ S, (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hF : ∀ v ∉ S, F v = kpLocalSphericalVector D₀ hA v (H v) (χ v))
    {f : (D₀).cocycle.Extension → ℂ} (hf : ∀ x, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (g₀ : (D₀).cocycle.Extension) :
    letI := (D₀).adelicTopology
    ∃ Q₀ : Set ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ), Q₀.Finite ∧
      ∀ᶠ x in 𝓝 g₀, ∀ t : Fin r → Kˣ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) ≠ 0 →
          (QuotientGroup.mk t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) ∈ Q₀ := by
  classical
  let := (D₀).adelicTopology
  have := (D₀).adelic_isTopologicalGroup hOpen
  have hp : Continuous (kpNumberFieldAdelicProjection D₀) :=
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ).continuous
  obtain ⟨x₀, hx₀⟩ := (D₀).coverMap_surjective g₀
  -- the finite places at which the coordinate of `x₀` leaves the lifted level
  have hfin₀ : {w : HeightOneSpectrum (𝓞 K) |
      x₀ (.inl w) ∉ (D₀).liftedLevel (.inl w)}.Finite :=
    Set.Finite.preimage Sum.inl_injective.injOn (eventually_cofinite.mp x₀.eventually)
  let T : Finset (HeightOneSpectrum (𝓞 K)) :=
    S.preimage Sum.inl Sum.inl_injective.injOn ∪ hfin₀.toFinset
  have hTS (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ T) : (Sum.inl w : NumberFieldPlace K) ∉ S :=
    fun h => hw (Finset.mem_union_left _ (Finset.mem_preimage.mpr h))
  have hTx (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ T) :
      x₀ (.inl w) ∈ (D₀).liftedLevel (.inl w) := by
    by_contra h
    exact hw (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  -- the neighbourhood of `g₀` of the elements `g₀ y` with `y` integral at the finite places
  have hU : {x : (D₀).cocycle.Extension | AdelicGL.finite K r
      (kpNumberFieldAdelicProjection D₀ (g₀⁻¹ * x)) ∈ FiniteAdelicGL.standardIntegral K r} ∈
        𝓝 g₀ := by
    have hopen : IsOpen {x : (D₀).cocycle.Extension | AdelicGL.finite K r
        (kpNumberFieldAdelicProjection D₀ (g₀⁻¹ * x)) ∈ FiniteAdelicGL.standardIntegral K r} :=
      (FiniteAdelicGL.standardIntegral K r).isOpen.preimage
        ((AdelicGL.finite K r).continuous.comp (hp.comp (continuous_const.mul continuous_id)))
    refine hopen.mem_nhds ?_
    simp only [Set.mem_ofPred_eq, inv_mul_cancel, map_one]
    exact (FiniteAdelicGL.standardIntegral K r).one_mem
  have hle := torusScalarPowerSubgroup_le_kpRationalPowerCenterTorus hζ c hc ρ hJ s hs hσ
  refine ⟨QuotientGroup.map _ _ (MonoidHom.id _) hle ''
      (QuotientGroup.mk' (torusScalarPowerSubgroup (U := Kˣ) c n r) ''
        {t : Fin r → Kˣ | (∀ i j, t i / t j ∈ powerSelmer K n T) ∧
          ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ powerSelmer K n T}),
    (finite_image_mk_torusScalarPowerSubgroup (NeZero.ne n) T c r).image _, ?_⟩
  filter_upwards [hU] with x hx t ht
  have hlevel (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ T) :
      kpAdelicGLEval r (.inl w) (kpNumberFieldAdelicProjection D₀ x) ∈
        adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
          (kpNumberFieldTamePlaces (K := K) n) r (.inl w) := by
    have hsplit : kpAdelicGLEval r (.inl w) (kpNumberFieldAdelicProjection D₀ x) =
        kpAdelicGLEval r (.inl w) (kpNumberFieldAdelicProjection D₀ g₀) *
          kpAdelicGLEval r (.inl w) (kpNumberFieldAdelicProjection D₀ (g₀⁻¹ * x)) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    rw [hsplit]
    refine mul_mem ?_ ?_
    · have h : (x₀ (.inl w)).right = kpAdelicGLEval r (.inl w)
          (kpNumberFieldAdelicProjection D₀ ((D₀).coverMap x₀)) := by
        rw [kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
        rfl
      rw [← hx₀, ← h]
      exact (((D₀).mem_liftedLevel_iff _ _).mp (hTx w hw)).2
    · rw [kpAdelicGLEval_mem_adelicTameLinearLevel_iff w (htame _ (hTS w hw))]
      rw [FiniteAdelicGL.mem_standardIntegral] at hx
      exact ⟨fun i j => hx.1 i j w, fun i j => hx.2 i j w⟩
  have hsel := mem_powerSelmer_of_pureTensor_ne_zero hζ c hc ρ hJ s hs hcoeff hA hH χ S htame hLH
    F hF1 hF hf hσ T hTS t x hlevel ht
  exact ⟨QuotientGroup.mk t, ⟨t, hsel, rfl⟩, rfl⟩

include hcoeff in
/-- **Local finiteness for an induced pure tensor.** Under the hypotheses of
`tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`, near every point of the adelic cover
the classes `t` modulo `kpRationalPowerCenterTorus` with `f(σ(t) x) ≠ 0` lie in a finite set. -/
theorem rationalTorus_locallyFinite_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {ε : rootsOfUnity n K →* ℂˣ}
    (hε : Function.Injective ε) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hcH ω ω')
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)),
      ∀ g, f (g * y) = f g) :
    letI := (D₀).adelicTopology
    ∀ g₀ : (D₀).cocycle.Extension,
      ∃ Q₀ : Set ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ), Q₀.Finite ∧
        ∀ᶠ x in 𝓝 g₀, ∀ t : Fin r → Kˣ,
          f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) ≠ 0 →
            (QuotientGroup.mk t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) ∈ Q₀ := by
  classical
  let := (D₀).adelicTopology
  let p := kpNumberFieldAdelicProjection D₀
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  by_cases hne : ∃ x₀ : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x₀) ≠ 0
  swap
  · push Not at hne
    intro g₀
    refine ⟨∅, Set.finite_empty, Filter.Eventually.of_forall fun x t ht => ?_⟩
    obtain ⟨x₀, hx₀⟩ :=
      (D₀).coverMap_surjective (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x)
    rw [← hx₀] at ht
    exact absurd (hne x₀) ht
  obtain ⟨_, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
  have hgen (a : rootsOfUnity n K) (e : (D₀).cocycle.Extension) :
      f (inl (D₀).cocycle a * e) = (ε a : ℂ) * f e := by
    let m : kpPowerCenterPreimage D₀ c :=
      ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩
    let mB : borelPreimage p := ⟨m, hB (hcH m.2)⟩
    have hm : p.subgroupComap _ mB = 1 := Subtype.ext (kpNumberFieldAdelicProjection_inl D₀ a)
    have hmod : borelHalfModulus p mB = 1 := by
      change (parabolicHalfCharacter K (BlockShape.singletons r)).toMonoidHom
        (p.subgroupComap _ mB) = 1
      rw [hm, map_one]
    change f ((m : (D₀).cocycle.Extension) * e) = _
    rw [htor ⟨m, hcH m.2⟩ e, hω'.2.1 m, hω.2.1 a,
      show borelHalfModulus p ⟨m, hB (hcH m.2)⟩ = 1 from hmod]
    simp
  have hEfin := kpStarExceptionalPlaces_finite D₀ hH
  let S' : Finset (NumberFieldPlace K) := S ∪ hEfin.toFinset
  have hS'S (v : NumberFieldPlace K) (hv : v ∉ S') : v ∉ S :=
    fun h => hv (Finset.mem_union_left _ h)
  have hS'E (v : NumberFieldPlace K) (hv : v ∉ S') : v ∉ kpStarExceptionalPlaces D₀ H :=
    fun h => hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  have htame (v : NumberFieldPlace K) (hv : v ∉ S') : v ∈ kpNumberFieldTamePlaces (K := K) n := by
    by_contra h
    exact hS'E v hv (Or.inl h)
  have hLH (v : NumberFieldPlace K) (hv : v ∉ S') :
      (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v := by
    by_contra h
    exact hS'E v hv (Or.inr h)
  have hF (v : NumberFieldPlace K) (hv : v ∉ S') :
      F v = kpLocalSphericalVector D₀ hA v (H v) (kpLocalSphericalCharacter D₀ H hB ω' v) :=
    kpNumberField_eq_kpLocalSphericalVector_of_pureTensor hζ c hc ρ hJ s hs hcoeff hA H hH hB ω'
      ε hε (fun hab => U.lift hab) (fun hab => U.isUnipotentLift hab) f F
      (S : Set (NumberFieldPlace K)) S.finite_toSet hF1 hpure hne htor
      (fun hab X e => hunip hab X e) hgen hlevel v (htame v hv) (hS'S v hv) (hLH v hv)
  exact fun g₀ => exists_finite_rationalTorus_support_of_pureTensor hζ c hc ρ hJ s hs hcoeff hOpen
    hπ hA hH (kpLocalSphericalCharacter D₀ H hB ω') S' htame hLH F
    (fun v hv => hF1 v (hS'S v hv)) hF hpure hσ g₀

include hcoeff in
/-- **The sum over the rational torus of an induced pure tensor.** Let `ω` be a quasicharacter of
`H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter` for an injective `ε`, `H` a family of local maximal
commutative subgroups, `ω'` a quasicharacter of `H̃_{*,𝔸}` as in `IsKPStarCharacter`, and
`f ∈ 𝓕_*(ω')` a pure tensor `∏ᶠ_v F_v` with `F_v = 1` on the lifted level for `v ∉ S`, right
invariant under the lifted levels away from `S`. Then `g ↦ ∑_t f(σ(t) g)` lies in `𝓕₀(ω)`. -/
theorem tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {ε : rootsOfUnity n K →* ℂˣ}
    (hε : Function.Injective ε) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hcH ω ω')
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)),
      ∀ g, f (g * y) = f g) :
    (fun g => ∑' q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ,
        f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g)) ∈
      kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω := by
  have hcent : ∀ m ∈ kpPowerCenterPreimage D₀ c, ∀ t : Fin r → Kˣ,
      m * σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) =
        σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * m :=
    fun m hm t => kpPowerCenterPreimage_commute_of_hcoeff hζ c hc ρ hJ s hs hcoeff m hm _
      (rational_mem_kpAdelicTorusPreimage D₀ σ hσ t)
  exact tsum_rationalTorus_mem_kpEisensteinSections hσ hB hOpen hπ hA ω hcH hω' hcent hf
    (rationalTorus_locallyFinite_of_pureTensor hζ c hc ρ hJ s hs hcoeff hOpen hπ hA hσ hε hω hH hω'
      hf S F hF1 hpure hlevel)

include hcoeff in
/-- **Finite support of the sum over the rational torus.** Under the hypotheses of
`tsum_rationalTorus_mem_kpEisensteinSections_of_pureTensor`, for every point `g` only finitely
many classes `q` modulo `kpRationalPowerCenterTorus` have `f(σ(q) g) ≠ 0`. -/
theorem finite_support_rationalTorus_of_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {ε : rootsOfUnity n K →* ℂˣ}
    (hε : Function.Injective ε) (hω : IsKPEisensteinCharacter D₀ c σ ε ω)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hcH ω ω')
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)),
      ∀ g, f (g * y) = f g) (g : (D₀).cocycle.Extension) :
    (Function.support fun q : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ =>
      f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * g)).Finite := by
  let := (D₀).adelicTopology
  obtain ⟨Q₀, hQ₀, hloc⟩ := rationalTorus_locallyFinite_of_pureTensor hζ c hc ρ hJ s hs hcoeff hOpen
    hπ hA hσ hε hω hH hω' hf S F hF1 hpure hlevel g
  refine hQ₀.subset fun q hq => ?_
  have h := hloc.self_of_nhds _ hq
  rwa [QuotientGroup.out_eq'] at h

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
