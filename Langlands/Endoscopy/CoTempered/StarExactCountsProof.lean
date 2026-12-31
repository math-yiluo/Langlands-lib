import Langlands.Endoscopy.CoTempered.StarExactCounts
import Langlands.Endoscopy.CoTempered.TableJacquet
import Langlands.Endoscopy.Classification.TraceScalarProof
import Langlands.Representation.Aubert.General.AlternatingOperator
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Unramified.SphericalConstituentExistenceProof

/-! # Computing the count along the image of a composition series -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep CategoryTheory Aubert.General
open SmoothRep.IrreducibleGrothendieckProof
open scoped Classical
universe g r h s b

#check StarExactCountsStatement

namespace StarExactCounts
variable {L : LocalGroup.{g}} {H : Type h} [Group H] [TopologicalSpace H]
    (Φ : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,h,s} ℂ H)
    (hx : PreservesFiniteLengthShortExact Φ) (T : Rep.{b} ℂ H)
    {A : SmoothRep.{0,g,r} ℂ L.X} {n : ℕ}

private theorem label (ha : A.IsAdmissible) (z : ObjectRepFiltration A.obj n)
    (hs : z.HasSimpleFactors) (j : Fin n) : ∃ π : L.Irr.{g,r},
    Nonempty ((gradedSmooth z j).representation.Equiv (L.model π).representation) := by
  let _ := LocalGroup.isNonarchimedean L
  let i : (z.subrepresentation j.succ).toRepresentation.IntertwiningMap A.representation :=
    { toLinearMap := (z.subrepresentation j.succ).toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  have adm : (gradedSmooth z j).IsAdmissible :=
    Unramified.SphericalExistence.isAdmissible_of_surjective
      (compactOpenCofinal_of_nonarchimedean L.X) (z.gradedProjection j).hom
      (z.gradedProjection_surjective j) (isAdmissible_of_injective i Subtype.val_injective ha)
  let c := irreducibleIsoClass (gradedSmooth z j) (hs j)
  obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose (show (gradedSmooth z j).IsIrreducible from hs j)).mp
      c.exists_eq.choose_spec.choose_spec
  exact ⟨⟨c,isAdmissible_of_equiv e.symm adm⟩,⟨e.symm⟩⟩

private theorem column (z : ObjectRepFiltration A.obj n) (hs : z.HasSimpleFactors)
    (lab : Fin n → L.Irr.{g,r})
    (e : ∀ j, Nonempty ((gradedSmooth z j).representation.Equiv (L.model (lab j)).representation))
    {f : L.Irr.{g,r} →₀ ℕ} (hf : ∀ π, HasJordanHolderMultiplicity A.obj (L.model π).obj (f π)) :
    f = ∑ j, Finsupp.single (lab j) 1 := by
  ext π
  rw [HasJordanHolderMultiplicity.unique (hf π) ⟨n,z,hs,rfl⟩]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [ObjectRepFiltration.factorMultiplicity,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  have he : Nonempty ((z.gradedRepresentation j).ρ.Equiv (L.model π).obj.ρ) ↔ lab j = π := by
    obtain ⟨a⟩ := e j
    exact ⟨fun ⟨b⟩ => TraceScalarProof.eq_of_equiv L _ _ ⟨a.symm.trans b⟩,fun h => h ▸ e j⟩
  simp only [he]

include hx in
private theorem start (hf : A.HasFiniteLength) [Subsingleton A.obj] :
    HasJordanHolderMultiplicity (Φ.obj A).obj T 0 := by
  have seq : IsShortExact (hom (𝟙 A)) (hom (𝟙 A)) := by
    refine ⟨Function.injective_id,Function.surjective_id,?_⟩
    ext v
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨v,rfl⟩⟩
  have h := hx (𝟙 A) (𝟙 A) hf hf hf seq
  rw [Φ.map_id] at h
  have hz (v : Φ.obj A) : v = 0 := by
    have hv : v ∈ LinearMap.range (hom (𝟙 (Φ.obj A))).toLinearMap := ⟨v,rfl⟩
    rw [h.2.2] at hv
    exact hv
  let _ : Subsingleton (Φ.obj A).representation.asModule :=
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  have fl : (Φ.obj A).HasFiniteLength := IsFiniteLength.of_subsingleton
  obtain ⟨m,t,ht⟩ := MultiplicityAdditivityProof.exists_series (A := (Φ.obj A).obj) fl
  have ht' : HasJordanHolderMultiplicity (Φ.obj A).obj T (t.factorMultiplicity T) := ⟨m,t,ht,rfl⟩
  have hh := jordanHolderShortExactAdditivity ℂ H _ _ _ T _ _ h.1 h.2.1 h.2.2 _ _ ht' ht'
  have := HasJordanHolderMultiplicity.unique ht' hh
  rwa [show t.factorMultiplicity T = 0 by omega] at ht'

private theorem transport {X Y : SmoothRep.{0,g,r} ℂ L.X} (e : X.representation.Equiv Y.representation)
    {m : ℕ} : HasJordanHolderMultiplicity (Φ.obj X).obj T m ↔
    HasJordanHolderMultiplicity (Φ.obj Y).obj T m :=
  equivJordanHolderMultiplicityTransport ℂ H _ _ T T (equivOfIso (Φ.mapIso (mkIso e)))
    (Representation.Equiv.refl _) m

include hx in
set_option maxHeartbeats 1500000 in
private theorem along (hf : A.HasFiniteLength) (z : ObjectRepFiltration A.obj n)
    (hs : z.HasSimpleFactors) (w : Fin n → ℕ)
    (hw : ∀ j, HasJordanHolderMultiplicity (Φ.obj (gradedSmooth z j)).obj T (w j)) :
    HasJordanHolderMultiplicity (Φ.obj A).obj T (∑ j, w j) := by
  let B (j : Fin (n+1)) := subrepresentation A (z.subrepresentation j)
  have len (j) : (B j).HasFiniteLength := subrepresentation_hasFiniteLength hf _
  let P (j) (a : ℕ) := HasJordanHolderMultiplicity (Φ.obj (B j)).obj T a
  have hzero : P 0 0 := by
    have : Subsingleton (B 0).obj := by
      dsimp only [B]
      rw [ObjectRepFiltration.subrepresentation_zero]
      change Subsingleton (⊥ : Submodule ℂ A.obj)
      exact Submodule.subsingleton_iff_eq_bot.mpr rfl
    exact start Φ hx T (len 0)
  have step (i : Fin n) (a : ℕ) (ha : P i.castSucc a) : P i.succ (a + w i) := by
    obtain ⟨f,he⟩ := filtration_step_shortExact z i
    let b : B i.castSucc ⟶ B i.succ := ofHom f
    let q : B i.succ ⟶ gradedSmooth z i := ofHom (z.gradedProjection i).hom
    have h := hx b q (len _) (len _) (hasFiniteLength_of_isIrreducible (hs i)) he
    exact jordanHolderShortExactAdditivity ℂ H _ _ _ T _ _ h.1 h.2.1 h.2.2 _ _ ha (hw i)
  have ex (j) : ∃ a, P j a := by
    induction j using Fin.induction with
    | zero => exact ⟨_,hzero⟩
    | succ i ih => exact ⟨_,step i _ ih.choose_spec⟩
  choose c hc using ex
  have cz : c 0 = 0 := HasJordanHolderMultiplicity.unique (hc 0) hzero
  have ce (i : Fin n) : c i.succ = c i.castSucc + w i :=
    HasJordanHolderMultiplicity.unique (hc _) (step i _ (hc _))
  have last : c (Fin.last n) = ∑ j, w j := by
    apply Nat.add_left_cancel (n := ∑ i : Fin n, c i.castSucc)
    calc
      _ = ∑ i, c i := (Fin.sum_univ_castSucc c).symm
      _ = ∑ i : Fin n, c i.succ := by rw [Fin.sum_univ_succ,cz,zero_add]
      _ = _ := by simp only [ce,Finset.sum_add_distrib]
  have hl := hc (Fin.last n)
  dsimp only [P,B] at hl
  rw [ObjectRepFiltration.subrepresentation_last,last] at hl
  exact (transport Φ T (subrepresentationTopEquiv A)).mp hl

end StarExactCounts

open StarExactCounts in
set_option maxHeartbeats 1000000 in
theorem starExactCounts : StarExactCountsStatement.{g,r,h,s,b} := by
  intro L H _ _ Φ hx A T adm len f w hf hw
  obtain ⟨n,z,hs⟩ := MultiplicityAdditivityProof.exists_series (A := A.obj) len
  choose lab e using label (L := L) adm z hs
  have col := column z hs lab e hf
  have mem (j : Fin n) : lab j ∈ f.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [HasJordanHolderMultiplicity.unique (hf (lab j)) ⟨n,z,hs,rfl⟩]
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨j,e j⟩⟩,inferInstance⟩).ne'
  rw [col,map_sum]
  simp only [Finsupp.linearCombination_single,one_smul]
  apply along Φ hx T len z hs (fun j => w (lab j))
  intro j
  exact (transport Φ T (e j).some).mpr (hw _ (mem j))

end Langlands.Endoscopy.CoTempered
