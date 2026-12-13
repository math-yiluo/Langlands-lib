import Langlands.Covering.KazhdanPatterson.KPJacquetTensorTransferStatement
import Langlands.Covering.KazhdanPatterson.KPLeviTensorFromCharacters
import Langlands.Covering.KazhdanPatterson.KPJacquetFiniteLength
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPRegularPowerDensity
import Langlands.BaseChange.CyclicInductionGaloisCompatibility

/-! # Character inputs for Jacquet transfer -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands

private theorem scalar_of_centralizing_torsion {F : Type} [Field F] {r n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) {g b : GeneralLinear r F}
    (hg : IsRegularElliptic g) (hc : Commute b g) (hb : b ^ n = 1) :
    ∃ z : rootsOfUnity n F, GeneralLinear.scalar z.val = b := by
  let E := AdjoinRoot g.val.charpoly
  let : Fact (Irreducible g.val.charpoly) := ⟨hg.2⟩
  let e := charpolyRootEvaluation g.val
  obtain ⟨_, _, hi, hcomm⟩ := regularMatrixCentralizerAlgebra F r g.val hg.1
  obtain ⟨a, ha⟩ := (hcomm b.val).2 (hc.map (Units.coeHom _))
  have han : a ^ n = 1 := by
    apply hi
    rw [map_pow, ha, map_one]
    exact congrArg Units.val hb
  obtain ⟨ζ, hζ⟩ := hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  obtain ⟨i, -, hi'⟩ := (hp.map_of_injective (algebraMap F E).injective).eq_pow_of_pow_eq_one han
  let u := (hp.isUnit (NeZero.ne n)).unit ^ i
  have hu : (u : F) = ζ ^ i := by simp [u]
  have hun : u ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hu, pow_right_comm, hp.pow_eq_one, one_pow, Units.val_one]
  refine ⟨⟨u, (mem_rootsOfUnity _ _).mpr hun⟩, Units.ext ?_⟩
  have he := congrArg e (show algebraMap F E (u : F) = a by rw [hu, map_pow, hi'])
  rw [AlgHom.commutes, show e a = b.val from ha] at he
  exact he

/-- The elliptic power geometry needed for separation of linear root traces. -/
theorem kpEllipticRootGeometry : KPEllipticRootGeometry := by
  intro F _ _ _ _ _ n _ hζ r hr
  constructor
  · intro x hx t
    constructor
    · intro ht
      have hxt : Commute t (x ^ n) := ht ▸ (Commute.refl t).pow_right n
      have hxx := (Commute.refl x).pow_right n
      have htx : Commute t x := by
        apply commute_of_mem_glCentralizer_of_isRegularSemisimple hx.1
        · rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
        · rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      obtain ⟨z, hz⟩ := scalar_of_centralizing_torsion hζ hx (hxt.mul_left hxx.inv_left)
        (by rw [htx.inv_right.mul_pow, inv_pow, ht, mul_inv_cancel])
      exact ⟨z, eq_mul_inv_iff_mul_eq.mp hz⟩
    · rintro ⟨z, rfl⟩
      rw [Commute.mul_pow (show Commute (GeneralLinear.scalar z.val) x from
        Matrix.GeneralLinearGroup.scalar_commute z.val x), ← map_pow,
        (mem_rootsOfUnity _ _).mp z.property, map_one, one_mul]
  · intro x hx U hU h
    obtain ⟨y, ⟨hyU, hy⟩, hp, -⟩ := EllipticStar.exists_regular_power (NeZero.ne n) x
      ((hU.inter (isOpen_regularElliptic F r)).mem_nhds ⟨h, hx⟩)
    refine ⟨y, hyU, isRegularElliptic_of_regular_mem_centralizer hr hy hp ?_⟩
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.refl y).pow_left n

/-- Three character results suffice for transfer to every standard Levi. -/
def KPJacquetTensorTransferReduction : Prop :=
  KPJacquetStarFormulaStatement → KPCoveredLeviStarDetectionStatement →
  KPTensorStarTraceStatement → KPJacquetTensorTransferStatement

theorem kpJacquetTensorTransfer_of_star : KPJacquetTensorTransferReduction := by
  intro formula detect tensor F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T r B hB π ω
    _ _ _ Q L _ hl J Jt
  exact kpLeviTensorFromCharacters tensor kpEllipticRootGeometry F n hζ hn hA H hH c hc ψ hψ
    D ε r B hB J Jt (detect F n hζ hn hA H hH c hc ψ hψ D ε r B hB Jt
      (kpNormalizedJacquet_hasFiniteLength_of_isIrreducible (G r) (D r) hn ε B L hl.1))
    (formula F n hζ hn hA H hH c hc ψ hψ D ε r B hB π L hl)

end Langlands.KazhdanPatterson
