import Langlands.Covering.KazhdanPatterson.KPLeviQuotientData
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair

/-! # Scalar lifts centralize the determinant-power block -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory Global Covering.GenuineAutomorphic
open private placeEval map_kpNumberFieldAdelicProjection from
  Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}

/-- All scalar lifts for a projection to the adelic linear group. -/
def blockScalarPreimage {G : Type} [Group G] (p : G →* AdelicGL K r) : Subgroup G :=
  (scalar : (Ideles K) →* AdelicGL K r).range.comap p

/-- Rational scalars with the given rational splitting. -/
def blockRationalScalars {G : Type} [Group G] (σ : RationalGL K r →* G) : Subgroup G :=
  (σ.comp (scalar : Kˣ →* RationalGL K r)).range

theorem blockRationalScalars_le {G : Type} [Group G] {p : G →* AdelicGL K r}
    {σ : RationalGL K r →* G} (hp : p.comp σ = AdelicGL.rational K r) :
    blockRationalScalars σ ≤ blockScalarPreimage p := by
  rintro _ ⟨a,rfl⟩
  refine ⟨diagonalUnits K a,?_⟩
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply p σ, hp,
    AdelicGL.rational, scalar, Matrix.GeneralLinearGroup.map_scalar]
  rfl

namespace KPTraceCoverData
open WeilHilbertSymbol
variable (C : KPTraceCoverData hζ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs

/-- At a single place use the determinant-power centralizer theorem in
Bruhat coordinates. -/
theorem local_scalar_commute (v : KTheory.NumberFieldPlace K) (x y : (C.datum.localCocycle v).Extension)
    (a : (placeCompletion K v)ˣ) (hx : x.right = scalar a)
    (hy : y.right ∈ determinantPowerSubgroup n r (placeCompletion K v)) : Commute x y := by
  have hn : (n : placeCompletion K v) ≠ 0 := by
    simpa only [map_natCast] using
      (map_ne_zero (algebraMap K (placeCompletion K v))).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
  have hsk (b d : (placeCompletion K v)ˣ) : WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v d b =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v b d)⁻¹ :=
    congrArg Inv.inv (SteinbergSymbol.swap (placeSteinbergSymbol hζ v) b d)
  have hx' : e v x ∈ centerPreimage (Q v) := by
    change (e v x).right ∈ Subgroup.center _
    rw [kpNumberFieldLocalBruhatEquiv_right, hx]
    exact (scalarToCenter a).property
  have hy' : e v y ∈ determinantPowerPreimage (Q v) n := by
    change (e v y).right ∈ determinantPowerSubgroup n r _
    rwa [kpNumberFieldLocalBruhatEquiv_right]
  have hc := centerPreimage_le_centralizer (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v) c (Q v)
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v) hsk n hn hA hx'
  change x * y = y * x
  apply (e v).injective
  rw [map_mul,map_mul]
  exact (Subgroup.mem_centralizer_iff.mp hc _ hy').symm

/-- The local commutations pass through the restricted product quotient. -/
theorem scalar_commute_idelePower (x : blockScalarPreimage P) (y : C.idelePower) :
    Commute x.val y.val := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨xl,rfl⟩ := C.datum.coverMap_surjective x
  obtain ⟨yl,rfl⟩ := C.datum.coverMap_surjective y
  obtain ⟨a,ha⟩ := hx
  change C.datum.coverMap xl * C.datum.coverMap yl = C.datum.coverMap yl * C.datum.coverMap xl
  rw [← map_mul, ← map_mul]
  apply congrArg C.datum.coverMap
  apply RestrictedProduct.ext
  intro v
  have hxv : (xl v).right = scalar (Units.map (placeEval v) a) := by
    rw [← C.datum.coverMap_right_apply, ← map_kpNumberFieldAdelicProjection C.datum _ v, ← ha,
      scalar, Matrix.GeneralLinearGroup.map_scalar]
  have hyv : (yl v).right ∈ determinantPowerSubgroup n r (placeCompletion K v) := by
    rw [← C.datum.coverMap_right_apply]
    exact C.idelePower_le_adelicPower hy v
  exact (C.local_scalar_commute v _ _ _ hxv hyv).eq

/-- Transport to a single covered Levi block. -/
theorem blockScalar_commute_power (B : BlockShape r) (hr : 0 < r) (i : Fin B.length)
    (x : blockScalarPreimage (coveredBlockProjection P B i))
    (y : coveredBlockPowerSubgroup P B n i) : Commute x.val y.val := by
  let X := fun i => C.inRank (B.size i)
  let f := C.fullBlockEquiv B X hr i
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨a,rfl⟩ := f.surjective x
  obtain ⟨b,rfl⟩ := f.surjective y
  change coveredBlockProjection P B i (f a) ∈ (scalar : Ideles K →* _).range at hx
  change determinant (coveredBlockProjection P B i (f b)) ∈ (powMonoidHom (α := Ideles K) n).range at hy
  dsimp only [f] at hx hy
  rw [fullBlockEquiv_projection] at hx hy
  exact ((X i).scalar_commute_idelePower ⟨a,hx⟩ ⟨b,hy⟩).map f

end KPTraceCoverData
end Langlands.KazhdanPatterson
