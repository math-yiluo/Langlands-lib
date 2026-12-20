import Langlands.Covering.KazhdanPatterson.KPLeviSmallScalarLift
import Langlands.Covering.KazhdanPatterson.KPLeviScalarReturns
import Langlands.Covering.KazhdanPatterson.KPLeviPowerGeneration

/-! # Finite scalar decompositions in the covered Levi blocks -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open GeneralLinear Global Covering.GenuineAutomorphic KTheory
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {r : ℕ}
  {G : Type} [Group G] {p : G →* AdelicGL K r} {σ : RationalGL K r →* G}

/-- Scalar idele correcting a determinant to an `n`th power when the degree and
rank are relatively prime. -/
def blockScalarCorrection (n r : ℕ) (a : Ideles K) : Ideles K := a ^ n.gcdB r

private theorem corrected_det (hc : n.Coprime r) (a : Ideles K) :
    a = blockScalarCorrection n r a ^ r * (a ^ n.gcdA r) ^ n := by
  have hbez := Nat.gcd_eq_gcd_ab n r
  rw [hc.gcd_eq_one, Nat.cast_one] at hbez
  rw [blockScalarCorrection, mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add, mul_comm (n.gcdA r), mul_comm (n.gcdB r), ← hbez, zpow_one]

private theorem scalar_defect (x : G) (hx : x ∈ blockScalarPreimage p) (g : G) :
    ⁅x,g⁆ ∈ p.ker := by
  obtain ⟨a,ha⟩ := hx
  rw [MonoidHom.mem_ker, map_commutatorElement, ← ha, commutatorElement_eq_one_iff_commute]
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

private theorem power_remainder (hc : n.Coprime r) (g t : G) (y : Ideles K)
    (ht : p t = scalar (blockScalarCorrection n r (determinant (p g)) * (y ^ n)⁻¹)) :
    t⁻¹ * g ∈ (powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p) := by
  let a := determinant (p g)
  refine ⟨y ^ r * a ^ n.gcdA r,?_⟩
  change (y ^ r * a ^ n.gcdA r) ^ n = determinant (p (t⁻¹ * g))
  have hd (b : Ideles K) : determinant (scalar b : AdelicGL K r) = b ^ r := by
    rw [determinant, scalar, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  rw [map_mul, map_inv, ht, map_mul, map_inv, hd, mul_pow, mul_pow, inv_pow, mul_inv_rev,
    inv_inv, ← pow_mul y, mul_comm r n, pow_mul, mul_assoc]
  congr 1
  exact eq_inv_mul_iff_mul_eq.mpr (corrected_det hc a).symm

variable [NeZero n]

theorem hasSmallScalarLevels_of_coprime [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : n.Coprime r) (ho : IsOpenMap p) (hi : IsLocallyInjective p)
    (hs : Function.Surjective p) (hσ : p.comp σ = AdelicGL.rational K r)
    (hcomm : ∀ x : blockScalarPreimage p,
      ∀ y : (powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p), Commute x.val y.val) :
    HasSmallScalarLevels ((powMonoidHom (α := Ideles K) n).range.comap (determinant.comp p))
      (blockRationalScalars σ) p.ker := by
  intro s h
  obtain ⟨U,V,hU,hsc,hcU,hV⟩ := exists_small_scalarLift ho hi h
  have hr := blockRationalScalars_le hσ
  refine ⟨U,hU,?_,hcU,fun x => hcomm ⟨_,hr x.property⟩,fun u => hcomm ⟨_,hsc u.property⟩,
    fun x => scalar_defect _ (hr x.property),fun u => scalar_defect _ (hsc u.property),?_⟩
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    exact (Commute.all a b).map (σ.comp scalar)
  obtain ⟨k,d,hd⟩ := finite_idele_scalar_representatives n (NeZero.pos n) V
  choose f hf using fun i => hs (scalar (d i))
  refine ⟨k,f,fun i => hcomm ⟨_,d i,(hf i).symm⟩,?_⟩
  intro g
  obtain ⟨i,a,v,y,he⟩ := hd (blockScalarCorrection n r (determinant (p g)))
  obtain ⟨u,hu⟩ := hV v v.property
  let b : blockRationalScalars σ := ⟨σ (scalar a),a,rfl⟩
  have hb : p b.val = scalar (diagonalUnits K a) := by
    change p (σ (scalar a)) = _
    rw [← MonoidHom.comp_apply p σ,hσ,AdelicGL.rational,scalar,Matrix.GeneralLinearGroup.map_scalar]
    rfl
  have ht : p (f i * b.val * u.val) =
      scalar (blockScalarCorrection n r (determinant (p g)) * (y ^ n)⁻¹) := by
    rw [map_mul, map_mul, hf, hb, hu, he, mul_inv_cancel_right, map_mul, map_mul]
    rfl
  exact ⟨i,b,u,⟨_,power_remainder hc g _ y ht⟩,(mul_inv_cancel_left _ g).symm⟩

namespace KPTraceCoverData
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "X" => fun i => C.inRank (B.size i)

theorem isOpenMap_coveredBlockProjection (hr : 0 < r) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsOpenMap (coveredBlockProjection P B i) := by
  let := C.topology
  let := C.datum.adelicTopology
  let := ((X) i).topology
  let := ((X) i).group
  let := ((X) i).datum.adelicTopology
  let e := (C.fullBlockHomeomorph B X hr i).toHomeomorph
  have he : ⇑(coveredBlockProjection P B i) = kpNumberFieldAdelicProjection ((X) i).datum ∘ e.symm := by
    funext g
    obtain ⟨x,rfl⟩ := e.surjective g
    rw [Function.comp_apply, e.symm_apply_apply]
    exact C.fullBlockEquiv_projection B X hr i x
  rw [he]
  exact (kpNumberFieldAdelicProjection_isOpenMap ((X) i).datum ((X) i).levels ((X) i).proj).comp
    e.symm.isOpenMap

/-- The small scalar level criterion holds for each block under the first
arithmetic assumption. -/
theorem hasSmallScalarLevels (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c) (i : Fin B.length) :
    letI := C.topology
    letI := C.datum.adelicTopology
    HasSmallScalarLevels (coveredBlockPowerSubgroup P B n i)
      (blockRationalScalars (coveredBlockRationalLift P B C.rationalLift C.projection_comp_rationalLift i))
      (coveredBlockProjection P B i).ker := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph C.datum C.levels C.proj
  exact hasSmallScalarLevels_of_coprime (IsKPLeviPowerMap.coprime (B := B) h1 i)
    (C.isOpenMap_coveredBlockProjection B hr i)
    (isLocallyInjective_coveredBlockProjection B i hp.isLocallyInjective)
    (C.surjective_coveredBlockProjection B i)
    (coveredBlockProjection_comp_rationalLift P B C.rationalLift C.projection_comp_rationalLift i)
    (C.blockScalar_commute_power B hr i)

end KPTraceCoverData
end Langlands.KazhdanPatterson
