import Langlands.Automorphic.InducedReciprocityIrreducible
import Langlands.Automorphic.InducedReciprocityUnitary
import Langlands.VirtualRepresentation.ExactMackey
import Langlands.VirtualRepresentation.Weil.GroupTransport
import Langlands.Weil.Representation.DirectSum
import Mathlib.GroupTheory.DoubleCoset

/-! # Mackey constituents of a relative reciprocity induction -/

noncomputable section

set_option autoImplicit false

universe uW

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open FiniteRepresentation Langlands.Global Langlands.Global.GeneralPosition

attribute [local instance] relativeGaloisTopology

private def mackeyDirectSumEquiv {G : Type} [Group G] (H K : Subgroup G)
    [H.FiniteIndex] {k : ℕ} (x : Fin k → G)
    (hx : Function.Bijective fun i => DoubleCoset.mk H K (x i))
    (B : FiniteRepresentation.{0, 0, uW} ℂ H) :
    FiniteRepresentation.Equiv (restrict K.subtype (induce H B))
      (directSum fun i => mackeyConstituent H K B (x i)⁻¹) := by
  classical
  let S := fun i => (conjugate H (x i)⁻¹).subgroupOf K
  let κ := fun i => conjugateRestriction H K (x i)⁻¹
  have hκ (i : Fin k) (s : S i) : (κ i s : G) = x i * (s.val : G) * (x i)⁻¹ := by
    change (x i)⁻¹⁻¹ * (s.val : G) * ((x i)⁻¹⁻¹)⁻¹ = _
    simp only [inv_inv]
  have hS (i : Fin k) (g : K) (hg : x i * (g : G) * (x i)⁻¹ ∈ H) : g ∈ S i := by
    change (x i)⁻¹⁻¹ * (g : G) * ((x i)⁻¹⁻¹)⁻¹ ∈ H
    simpa only [inv_inv] using hg
  have hcover (g : G) : ∃ (a : H) (i : Fin k) (b : K), g = (a : G) * (x i * (b : G)) := by
    obtain ⟨i, hi⟩ := hx.surjective (DoubleCoset.mk H K g)
    obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.eq.mp hi
    exact ⟨⟨a, ha⟩, i, ⟨b, hb⟩, he.trans (mul_assoc a (x i) b)⟩
  have hdisj (a a' : H) (i j : Fin k) (b b' : K)
      (he : (a : G) * (x i * (b : G)) = (a' : G) * (x j * (b' : G))) : i = j := by
    apply hx.injective
    simpa only [DoubleCoset.mk_mem_mul, DoubleCoset.mk_mul_mem] using
      congrArg (DoubleCoset.mk H K) he
  let e := mackeyEquiv H K.subtype x S κ hκ hS hcover hdisj B
  let C := fun i => mackeyConstituent H K B (x i)⁻¹
  let d := DirectSum.linearEquivFunOnFintype ℂ (Fin k) (fun i => (C i : Type uW))
  refine Representation.Equiv.mk (e.trans d.symm) (fun g => LinearMap.ext fun v => ?_)
  apply d.injective
  funext i
  change d (d.symm (e ((restrict K.subtype (induce H B)).representation g v))) i =
    d ((directSum C).representation g (d.symm (e v))) i
  have hi : e ((restrict K.subtype (induce H B)).representation g v) i =
      (C i).representation g (e v i) :=
    mackeyMap_intertwines H K.subtype x S κ hκ B g v i
  exact (congrFun (d.apply_symm_apply _) i).trans
    (hi.trans (congrArg ((C i).representation g)
      (congrFun (d.apply_symm_apply (e v)) i).symm))

section Tower

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
  [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- The relative Mackey summand for a representative `g` of
`W_{L/D} \ W_{L/F} / W_{L/E}`, expressed on the actual upper relative Weil group. -/
def mackeyReciprocityConstituent (ξ : HeckeCharacter D) (g : RelativeWeilGroup c F L) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L) := by
  letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  letI : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  have hNH : ideleClassSubgroup c F L ≤ H := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c D L a, restrictionInclusion_inclusion c F L D h a⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  exact restrict ι.rangeRestrict
    (mackeyConstituent H ι.range (characterLine (rangeReciprocityCharacter c F D L h ξ)) g⁻¹)

set_option maxHeartbeats 1200000 in
/-- The upper relative Weil restriction of a regular unitary reciprocity
induction is the direct sum of the irreducible unitary Mackey constituents. -/
theorem exists_mackey_reciprocity_decomposition [NumberField.IsTotallyComplex F]
    (ξ : HeckeCharacter D) (hreg : Harris.IsRelativelyRegular F ξ) (hξ : ξ.IsUnitary) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    letI : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
    let ι := (restrictionInclusion c F L E h).toMonoidHom
    let H := (restrictionInclusion c F L D h).toMonoidHom.range
    ∃ (k : ℕ) (x : Fin k → RelativeWeilGroup c F L),
      Function.Bijective (fun i => DoubleCoset.mk H ι.range (x i)) ∧
      let A := fun i => mackeyReciprocityConstituent.{uW} c F E D L h ξ (x i)
      (∀ i, (A i).IsIrreducible ∧ (A i).IsUnitary) ∧
      Nonempty (FiniteRepresentation.Equiv
        (restrict ι (inducedReciprocityRepresentation.{0, uW} c F D L h ξ)) (directSum A)) := by
  classical
  let : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let N := ideleClassSubgroup c F L
  let χ := rangeReciprocityCharacter c F D L h ξ
  obtain ⟨hNH, hχ⟩ := rangeReciprocityCharacter_exactStabilizer c F D L h ξ hreg
  have hNK : N ≤ ι.range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c E L a, restrictionInclusion_inclusion c F L E h a⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  have : Finite (Quotient (QuotientGroup.rightRel H)) :=
    Finite.of_equiv (RelativeWeilGroup c F L ⧸ H)
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  have hf (a b : RelativeWeilGroup c F L) (hab : QuotientGroup.rightRel H a b) :
      DoubleCoset.mk H ι.range a = DoubleCoset.mk H ι.range b :=
    DoubleCoset.eq.mpr
      ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab, 1, ι.range.one_mem, by group⟩
  let f := Quotient.lift (s := QuotientGroup.rightRel H)
    (DoubleCoset.mk H ι.range) hf
  have hsurj : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q ?_
    intro g
    exact ⟨Quotient.mk _ g, rfl⟩
  have := Finite.of_surjective f hsurj
  let Q := DoubleCoset.Quotient (G := RelativeWeilGroup c F L) H ι.range
  let : Fintype Q := Fintype.ofFinite Q
  let index := (Fintype.equivFin Q).symm
  let x := fun i => (index i).out
  have hx : Function.Bijective (fun i => DoubleCoset.mk H ι.range (x i)) :=
    (show (fun i => DoubleCoset.mk H ι.range (x i)) = index from
      funext fun _ => DoubleCoset.out_eq' _).symm ▸ index.bijective
  refine ⟨_, x, hx, ?_, ?_⟩
  · intro i
    let S := (conjugate H (x i)⁻¹).subgroupOf ι.range
    let κ := conjugateRestriction H ι.range (x i)⁻¹
    let B := characterLine.{0, uW} χ
    let C := mackeyConstituent H ι.range B (x i)⁻¹
    have hU : B.IsUnitary := characterLine_isUnitary χ
      (fun a => norm_reciprocityCharacter_apply c D L hξ _)
    have hI := mackeyConstituent_irreducible_of_exactStabilizer N H ι.range hNH hNK χ hχ (x i)⁻¹
    let e : FiniteRepresentation.Equiv (characterLine.{0, 0} χ) B :=
      (characterLineEquiv χ).trans (characterLineEquiv χ).symm
    let eC : FiniteRepresentation.Equiv
        (mackeyConstituent H ι.range (characterLine.{0, 0} χ) (x i)⁻¹) C :=
      induceEquivOfEquiv S
        { toLinearEquiv := e.toLinearEquiv
          isIntertwining' := fun s => e.isIntertwining' (κ s) }
    have hC : C.IsIrreducible :=
      (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv eC).mp hI
    exact ⟨(isIrreducible_restrict_iff ι.rangeRestrict ι.rangeRestrict_surjective C).mpr hC,
      isUnitary_restrict ι.rangeRestrict (isUnitary_induce S _
        (isUnitary_restrict κ hU))⟩
  · let B := characterLine.{0, uW} χ
    let eχ : FiniteRepresentation.Equiv (characterLine.{0, 0} χ) B :=
      (characterLineEquiv χ).trans (characterLineEquiv χ).symm
    let e := (inducedReciprocityRepresentationEquiv.{0, uW} c F D L h ξ).trans
      (induceEquivOfEquiv H eχ)
    let C := fun i => mackeyConstituent H ι.range B (x i)⁻¹
    let eM := restrictEquiv ι.rangeRestrict (mackeyDirectSumEquiv H ι.range x hx B)
    refine ⟨(restrictEquiv ι e).trans (eM.trans ?_)⟩
    exact Representation.Equiv.mk (LinearEquiv.refl ℂ (directSum C)) (fun _ => rfl)

end Tower

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
