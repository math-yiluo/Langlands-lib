import Langlands.Endoscopy.Weighted.TameKummerField
import Langlands.Endoscopy.Weighted.LabelledChart
import Langlands.Endoscopy.Weighted.LabelLatticeActionProof
import Langlands.GroupScheme.Torus.FixedFieldSplitting
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # A common Kummer field splitting the tori of two labelled charts -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard
open LocalGalois LocalGalois.Separable Henniart.Laumon IsLocalRing ValuativeRel

set_option backward.isDefEq.respectTransparency false

/-- The product of two indices prime to a prime `p`. -/
def TameIndex.mul {p : ℕ} (hp : p.Prime) (n m : TameIndex p) : TameIndex p :=
  ⟨n.val * m.val, Nat.mul_pos n.prop.1 m.prop.1,
    fun h => (hp.dvd_mul.mp h).elim n.prop.2 m.prop.2⟩

/-- The index `1`, prime to every prime. -/
def TameIndex.one {p : ℕ} (hp : p.Prime) : TameIndex p :=
  ⟨1, one_pos, fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)⟩

section Frame

variable {k : Type*} [Field k] [Finite k] {F : Type*} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F

private local instance tameSplitNormedField : NontriviallyNormedField F := localNormedField F
private local instance tameSplitUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance tameSplitComplete : CompleteSpace F := localNormedField_complete F

/-- With `q` the cardinality of the residue field, `q ^ M - 1` is prime to `p`. -/
theorem FieldFrame.not_dvd_teichOrder (A : FieldFrame k F) {M : ℕ} (hM : 0 < M) :
    ¬ ringChar k ∣ Nat.card (ResidueField (baseIntegers F)) ^ M - 1 := by
  have hq : Nat.card (ResidueField (baseIntegers F)) = Nat.card k :=
    (Nat.card_congr (localResidueEquiv F).toEquiv).trans A.card
  let := Fintype.ofFinite k
  obtain ⟨n, hp, hn⟩ := FiniteField.card k (ringChar k)
  have hdvd : ringChar k ∣ Nat.card (ResidueField (baseIntegers F)) ^ M := by
    rw [hq, Nat.card_eq_fintype_card, hn, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero n.ne_zero hM.ne')
  have h0 := teichOrder_ne_zero F hM
  intro h
  have h1 := Nat.dvd_sub hdvd h
  rw [Nat.sub_sub_self (by omega)] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- The index `q ^ M - 1`, prime to `p`. -/
def FieldFrame.teichIndex (A : FieldFrame k F) {M : ℕ} (hM : 0 < M) : TameIndex (ringChar k) :=
  ⟨Nat.card (ResidueField (baseIntegers F)) ^ M - 1,
    Nat.pos_of_ne_zero (teichOrder_ne_zero F hM), A.not_dvd_teichOrder hM⟩

/-- Every element of the maximal unramified extension lies in a Kummer field. -/
theorem TameFrame.exists_mem_kummerField (B : TameFrame A) {x : Ω}
    (hx : x ∈ inertiaFixedField F) : ∃ n, x ∈ B.kummerField n := by
  obtain ⟨M, hM, ζ, hζ, hxζ⟩ := exists_teich_of_mem_inertiaFixedField F hx
  refine ⟨A.teichIndex hM, ?_⟩
  have hζe : (ζ : Ω) ^ (A.teichIndex hM).val = 1 := by
    show (ζ : Ω) ^ (Nat.card (ResidueField (baseIntegers F)) ^ M - 1) = 1
    have h := congrArg (fun z : extensionIntegers F Ω => (z : Ω)) hζ.pow_eq_one
    simpa using h
  exact (IntermediateField.adjoin_simple_le_iff.mpr
    (B.mem_kummerField_of_pow_eq_one _ hζe)) hxζ

/-- An automorphism fixing every Kummer field fixes the tame field. -/
theorem TameFrame.fixes_tameField (B : TameFrame A) {g : Gal(Ω/F)}
    (hg : ∀ n, g ∈ (B.kummerField n).fixingSubgroup) (x : B.tameField) : g x.val = x.val := by
  let H : Subgroup Gal(Ω/F) := ⨅ n, (B.kummerField n).fixingSubgroup
  have hle : ∀ n, B.kummerField n ≤ IntermediateField.fixedField H := fun n =>
    (IntermediateField.le_iff_le H (B.kummerField n)).mpr (iInf_le _ n)
  have htame : B.tameField ≤ IntermediateField.fixedField H := by
    refine sup_le (fun y hy => ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · obtain ⟨n, hn⟩ := B.exists_mem_kummerField hy
      exact hle n hn
    · rintro _ ⟨n, rfl⟩
      exact hle n (B.root_mem_kummerField n)
  exact (IntermediateField.mem_fixedField_iff H _).mp (htame x.2) g (Subgroup.mem_iInf.mpr hg)

end Frame

section Chart

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

namespace LabelledChart

/-- Automorphisms realizing the same tame operator act in the same way on the characters
of two labelled charts over the same label. -/
theorem latticeAction_eq_of_realizes (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l U)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    {τ : TameOperator k} {g : Gal(SeparableClosure F/F)} {g' : Gal(SeparableClosure L/L)}
    {σ : Gal(P.tame.tameField/F)} {σ' : Gal(Q.tame.tameField/L)}
    (hσ : τ.Realizes P.tame σ) (hg : ∀ a : P.tame.tameField, g a.val = (σ a).val)
    (hσ' : τ.Realizes Q.tame σ') (hg' : ∀ b : Q.tame.tameField, g' b.val = (σ' b).val) :
    latticeAction A.characters g = latticeAction B.characters g' := by
  have ha := labelLatticeAction S ρ P.grading π.proj π₀ A.point l A.characters
    tameOperatorStatement tameEquivariance toralAlgorithm hp P.matches_quotient A.label A.chart
  have hb := labelLatticeAction S ρ Q.grading π'.proj π₀ B.point l B.characters
    tameOperatorStatement tameEquivariance toralAlgorithm hp Q.matches_quotient B.label B.chart
  obtain ⟨w, hw, _⟩ := ha.1 τ
  rw [(ha.2.1 τ g σ hσ hg w).mp hw, (hb.2.1 τ g' σ' hσ' hg' w).mp hw]

/-- An automorphism fixing the tame field acts trivially on the characters. -/
theorem latticeAction_eq_id (A : LabelledChart P ρ S l T)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    {g : Gal(SeparableClosure F/F)} (hg : ∀ a : P.tame.tameField, g a.val = a.val) :
    latticeAction A.characters g = LinearMap.id := by
  obtain ⟨_, _, hs⟩ := tameOperatorStatement P.tame
  obtain ⟨τ, hτ, _⟩ := hs 1
  rw [A.latticeAction_eq_of_realizes A hp hτ (g := g) (fun a => hg a) hτ
    (g' := 1) (fun a => rfl)]
  refine LinearMap.ext fun x => ?_
  simp [latticeAction]

/-- An automorphism fixing the tame field fixes every geometric character. -/
theorem galoisRepresentation_eq_self (A : LabelledChart P ρ S l T)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    {g : Gal(SeparableClosure F/F)} (hg : ∀ a : P.tame.tameField, g a.val = a.val)
    (χ : geometricCharacters T) :
    characterLattice.galoisRepresentation F (SeparableClosure F) T g χ = χ := by
  have h := LinearMap.congr_fun (A.latticeAction_eq_id hp hg) (A.characters.symm χ)
  simp only [latticeAction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply] at h
  simpa using congrArg A.characters h

/-- Some Kummer field splits the torus of a labelled chart, and so does every larger one. -/
theorem exists_kummerField_fixes (A : LabelledChart P ρ S l T) (hT : IsTorus T.toGrp)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) :
    ∃ n : TameIndex (ringChar k), ∀ m : TameIndex (ringChar k), n.val ∣ m.val →
      ∀ g ∈ (P.tame.kummerField m).fixingSubgroup, ∀ χ : geometricCharacters T,
        characterLattice.galoisRepresentation F (SeparableClosure F) T g χ = χ := by
  classical
  have hpr : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let H : Subgroup Gal(SeparableClosure F/F) :=
    { carrier := {g | ∀ χ : geometricCharacters T,
        characterLattice.galoisRepresentation F (SeparableClosure F) T g χ = χ}
      mul_mem' := fun {a b} ha hb χ => by
        rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := fun χ => by
        change characterLattice.galoisRepresentation F (SeparableClosure F) T 1 χ = χ
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {a} ha χ => by
        change characterLattice.galoisRepresentation F (SeparableClosure F) T a⁻¹ χ = χ
        calc characterLattice.galoisRepresentation F (SeparableClosure F) T a⁻¹ χ =
            characterLattice.galoisRepresentation F (SeparableClosure F) T a⁻¹
              (characterLattice.galoisRepresentation F (SeparableClosure F) T a χ) := by
              rw [ha χ]
          _ = χ := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Module.End.one_apply] }
  obtain ⟨E₀, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside (SeparableClosure F) T.toGrp hT
  have hopen : IsOpen (H : Set Gal(SeparableClosure F/F)) :=
    Subgroup.isOpen_mono (fun g hg χ =>
      WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup T E₀ hsplit hg χ)
      E₀.fixingSubgroup_isOpen
  have hcpt : IsCompact (H : Set Gal(SeparableClosure F/F))ᶜ :=
    hopen.isClosed_compl.isCompact
  have : Nonempty (TameIndex (ringChar k)) := ⟨TameIndex.one hpr⟩
  obtain ⟨n, hn⟩ := hcpt.elim_directed_family_closed
    (fun n : TameIndex (ringChar k) =>
      ((P.tame.kummerField n).fixingSubgroup : Set Gal(SeparableClosure F/F)))
    (fun n => IntermediateField.fixingSubgroup_isClosed (P.tame.kummerField n))
    (by
      refine Set.disjoint_left.mpr fun g hgH hg => hgH fun χ => ?_
      have hg' : ∀ n, g ∈ (P.tame.kummerField n).fixingSubgroup := Set.mem_iInter.mp hg
      exact A.galoisRepresentation_eq_self hp (P.tame.fixes_tameField hg') χ)
    (fun a b => ⟨TameIndex.mul hpr a b,
      IntermediateField.fixingSubgroup_le (P.tame.kummerField_mono (dvd_mul_right a.val b.val)),
      IntermediateField.fixingSubgroup_le (P.tame.kummerField_mono (dvd_mul_left b.val a.val))⟩)
  refine ⟨n, fun m hm g hg χ => ?_⟩
  have hgn : g ∈ (P.tame.kummerField n).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (P.tame.kummerField_mono hm) hg
  by_contra hχ
  exact Set.disjoint_left.mp hn (fun h => hχ (h χ)) hgn

/-- One Kummer index `n` such that `E_n` splits the tori of two labelled charts over the same
label. -/
theorem exists_common_kummerField_splitting (A : LabelledChart P ρ S l T)
    (B : LabelledChart Q ρ S l U) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k)) :
    ∃ n : TameIndex (ringChar k),
      IsSplitTorus ((CommGroupScheme.baseChange
        (algebraBaseMap F (P.tame.kummerField n))).obj T).toGrp ∧
      IsSplitTorus ((CommGroupScheme.baseChange
        (algebraBaseMap L (Q.tame.kummerField n))).obj U).toGrp := by
  have hpr : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨a, ha⟩ := A.exists_kummerField_fixes hT hp
  obtain ⟨b, hb⟩ := B.exists_kummerField_fixes hU hp
  refine ⟨TameIndex.mul hpr a b, ?_, ?_⟩
  · exact isSplitTorus_of_fixingSubgroup T hT _ (ha _ (dvd_mul_right a.val b.val))
  · exact isSplitTorus_of_fixingSubgroup U hU _ (hb _ (dvd_mul_left b.val a.val))

end LabelledChart

end Chart

end Langlands.Endoscopy.Weighted
