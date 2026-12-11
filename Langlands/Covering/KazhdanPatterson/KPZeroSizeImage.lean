import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceCases

/-! # The standard intertwiner image in matrix size zero -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl inl_injective projection)
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear 0 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coefficients_surjective_zeroSize : Function.Surjective (inl σ) :=
  fun x => ⟨x.left, NormalizedTwoCocycle.Extension.ext rfl (Subsingleton.elim _ _)⟩

/-- In matrix size zero a vector is determined by evaluation of its scalar function at `1`. -/
theorem scalarValue_one_injective_zeroSize (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    Function.Injective (P.scalarValueLinear hn 1) := by
  let := D.topology
  have hscale (f : (P.principalSeries hn).obj) (a : rootsOfUnity n F) :
      P.scalarValue hn f (inl σ a) = (ε.val a : ℂ) * P.scalarValue hn f 1 := by
    have h := P.scalarValue_action hn (inl σ a) 1 f
    rw [one_mul, GenuineSmoothRep.coefficient_action (inl σ) ε (P.principalSeries hn) a f] at h
    exact h.symm
  intro f f' he
  apply P.scalarValue_injective hn
  funext x
  obtain ⟨a, rfl⟩ := coefficients_surjective_zeroSize x
  rw [hscale, hscale]
  exact congrArg ((ε.val a : ℂ) * ·) he

set_option maxHeartbeats 400000 in
/-- The principal series of the zero-size cover has a vector with scalar value `1` at `1`. -/
theorem exists_scalarValue_one_eq_one_zeroSize [NeZero n] (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    ∃ f : (P.principalSeries hn).obj, P.scalarValue hn f 1 = 1 := by
  let := D.topology
  let e := MulEquiv.ofBijective (inl σ) ⟨inl_injective σ, coefficients_surjective_zeroSize⟩
  let S : σ.Extension →* ℂ := (Units.coeHom ℂ).comp (ε.val.comp e.symm.toMonoidHom)
  have hU (x : σ.Extension) (hx : x ∈ kpBorelRadical D hn) : x = 1 := by
    change x ∈ (kpRadicalSection σ hn (BlockShape.singletons 0)).range at hx
    obtain ⟨b, rfl⟩ := hx
    rw [Subsingleton.elim b 1, map_one]
  have hΩ (a : P.subgroup) :
      S ((a : leviPreimage (BlockShape.singletons 0) σ) : σ.Extension) = (P.character a : ℂ) := by
    obtain ⟨b, hb⟩ := coefficients_surjective_zeroSize (a.val : σ.Extension)
    have ha :
        (⟨leviPreimageCoefficientInclusion (BlockShape.singletons 0) σ b,
          P.maximal.center_le
            (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons 0) σ b)⟩ :
            P.subgroup) = a := Subtype.ext (Subtype.ext hb)
    rw [← ha, P.coefficient]
    change (ε.val (e.symm (e b)) : ℂ) = _
    rw [MulEquiv.symm_apply_apply]
  have hRange : Set.range D.lift = ({1} : Set σ.Extension) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      rw [Subsingleton.elim b 1, map_one]
      exact Set.mem_singleton 1
    · intro hx
      obtain rfl : x = 1 := Set.mem_singleton_iff.mp hx
      exact ⟨1, map_one _⟩
  let L : OpenSubgroup σ.Extension := ⟨⊥, by
    change IsOpen ((⊥ : Subgroup σ.Extension) : Set σ.Extension)
    rw [Subgroup.coe_bot, ← hRange]
    exact D.isOpenEmbedding_lift.isOpen_range⟩
  have hΩ' (a : P.subgroup) (y : σ.Extension) :
      S (((a : leviPreimage (BlockShape.singletons 0) σ) : σ.Extension) * y) =
        (kpBorelHalfModulus D hn a : ℂ) * (P.character a : ℂ) * S y := by
    rw [map_mul, hΩ, kpBorelHalfModulus_eq_one_of_rank_zero, Units.val_one, one_mul]
  obtain ⟨f, hf⟩ := P.exists_scalarValue_eq_of_rank hn S
    (fun x hx y => by rw [hU x hx, one_mul]) hΩ' L
    (fun k y => by
      have hk : (k : σ.Extension) = 1 := k.property
      rw [hk, mul_one])
  exact ⟨f, (congrFun hf 1).trans (map_one S)⟩

/-- The carrier of the actual intertwiner image is a complex line. -/
def KPZeroSizeImageIsLine
    {P Q : KPPrincipalSeriesCharacter σ D ε} (I : KPPrincipalSeriesIntertwiner hn P Q) : Prop :=
  letI := D.topology
  Nonempty ((kpPrincipalSeriesIntertwinerImage hn I).obj ≃ₗ[ℂ] ℂ)

set_option maxHeartbeats 500000 in
/-- The standard integral in matrix size zero has a one-dimensional image. -/
theorem kpZeroSizeImageIsLine [NeZero n]
    {P : KPPrincipalSeriesCharacter σ D ε} {g : σ.Extension}
    {hg : projection σ g = GeneralLinear.permutation 0 F Fin.revPerm}
    {μ : @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g)}
    (hμ : letI := D.topology; letI := kpIntertwiningBorel σ D hn g; μ.IsHaarMeasure)
    {I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg)}
    (hI : HasKPIntertwiningIntegral hn P hg μ I) : KPZeroSizeImageIsLine hn I := by
  let := D.topology
  have hI0 : I ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := exists_scalarValue_one_eq_one_zeroSize hn P
    have hf0 : I f = 0 := by
      rw [h0]
      rfl
    have hf' := HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero hn hμ hI rfl f hf0
    rw [hf', KPPrincipalSeriesCharacter.scalarValue_zero] at hf
    exact zero_ne_one hf
  let E := kpPrincipalSeriesIntertwinerImage hn I
  let L := kpImageScalarValueOne hn I
  have hinj : Function.Injective L :=
    (scalarValue_one_injective_zeroSize hn (P.weylTwist hg)).comp
      (((P.weylTwist hg).principalSeries hn).obj.subtype_injective I.range)
  let : Nontrivial E.obj := nontrivial_kpPrincipalSeriesIntertwinerImage hn hI0
  obtain ⟨x, hx⟩ := exists_ne (0 : E.obj)
  have hLx : L x ≠ 0 := fun h => hx (hinj (h.trans (map_zero L).symm))
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, fun c => ⟨(c / L x) • x, by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hLx]⟩⟩⟩

end Langlands.KazhdanPatterson
