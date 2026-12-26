import Langlands.Endoscopy.GenericIntertwining.PadicEvenBlocks
import Langlands.Endoscopy.GenericIntertwining.PadicSignedArtinProof
import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasisProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalCorootLabelsProof
import Langlands.Endoscopy.GenericIntertwining.PadicBlockDualityProof
import Langlands.Endoscopy.GenericIntertwining.PadicBlockWeightsProof

/-! # Signed diagonals on the returning even orthogonal coroot fibres -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ClassicalFold ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical

universe u v

namespace ArtinBlocks

variable {n : ℕ} {L : Levi .even n} {l : Fin n}

private lemma even_signs (hL : L.Standard)
    (hg : ∀ α i, L.galois.act α i = if i = l then -α i else α i) (β : Weight n) :
    DiagramSigns L β (fun j => decide (j.val l < 0)) := by
  have inv (a : Lattice n) : restrict L (L.galois.act a) = restrict L a := by
    funext y
    by_cases hy : y ∈ L.splitCenter
    · simpa only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hy, ite_true, hy.1]
        using L.galois.dotProduct_act a y
    · exact (ite_eq_right hy).trans (ite_eq_right hy).symm
  have mem (j : ↥(lines L β)) : L.galois.act j.val ∈ lines L β := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp j.property
    refine Finset.mem_filter.mpr ⟨?_, (inv _).trans h2⟩
    rw [← hL.2.1]
    exact Finset.mem_image_of_mem _ h1
  let σ : ↥(lines L β) → ↥(lines L β) := fun j => ⟨_,mem j⟩
  have step (j : ↥(lines L β)) (i : Fin n) :
      (σ j).val i = if i = l then -j.val i else j.val i := hg _ i
  refine ⟨σ, ?_, fun _ => rfl, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext i
    simp only [step]
    split <;> simp
  · intro j hj
    have hn : j.val l ≠ 0 := by
      intro hz
      apply hj
      apply Subtype.ext
      funext i
      by_cases hi : i = l <;> simp [step,hi,hz]
    rcases lt_or_gt_of_ne hn with h | h
    · simp [step,h,not_lt_of_ge h.le]
    · simp [step,h,not_lt_of_ge h.le]
  · intro j hj
    have h := step j l
    rw [hj,ite_eq_left rfl] at h
    have hz : j.val l = 0 := by omega
    simp [hz,OddUnitary]

private lemma even_zero (hL : L.Standard)
    (hg : ∀ α i, L.galois.act α i = if i = l then -α i else α i)
    {i : Fin n} (hi : 0 < L.level i) {χ : Weight n} (hi' : χ = restrict L (axis i))
    {a : Lattice n} (ha : a ∈ standardLines L χ) : a l = 0 := by
  have hl : L.level l = 0 := by
    have h := hg L.level l
    rw [hL.2.2,ite_eq_left rfl] at h
    omega
  have hlev : L.level ∈ L.splitCenter := ⟨hL.2.2, fun _ h => (Finset.mem_filter.mp h).2⟩
  obtain ⟨hm,hr⟩ := Finset.mem_filter.mp ha
  have h : dotProduct a L.level = dotProduct (axis i) L.level := by
    have he : restrict L a = restrict L (axis i) := hr.trans hi'
    simpa only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hlev, ite_true]
      using congrFun he L.level
  simp only [reduceCtorEq, ite_false, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hm
  rcases hm with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · by_cases hj : l = j
    · subst j
      simp [axis, single_dotProduct, hl] at h
      omega
    · simp [axis, hj]
  · by_cases hj : l = j
    · subst j
      simp [axis, neg_dotProduct, single_dotProduct, hl] at h
      omega
    · simp [axis, hj]

variable {m r : ℕ} {A B s : Finset (Lattice n)}

private theorem even_difference (h : DifferenceLabels A B s)
    (f : Fin m ≃ ↥A) (g : Fin r ≃ ↥B) :
    ∃ j : Fin m × Fin r ≃ ↥s, ∀ a, (j a).val = (f a.1).val - (g a.2).val := by
  let t : ↥A × ↥B → ↥s := fun a => ⟨a.1.val - a.2.val, h.1 _ a.1.property _ a.2.property⟩
  have ht : Function.Bijective t := by
    constructor
    · intro a b hab
      exact (h.2 _ (t b).property).unique (congrArg Subtype.val hab) rfl
    · intro z
      obtain ⟨a,ha,-⟩ := h.2 _ z.property
      exact ⟨a, Subtype.ext ha⟩
  exact ⟨(f.prodCongr g).trans (Equiv.ofBijective t ht), fun _ => rfl⟩

private lemma even_mixed {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (e : ReciprocityFamily F) (w : ClassicalReflection.Tower.base F)
    (hw : reciprocityUnits F e (baseExtension F) w = -1)
    (η : ClassicalReflection.Tower.base F →ₜ* ℂˣ) (τ : Lattice n →+ Additive ℂˣ)
    {l : Fin n} (X : Parameter.LRep .nonarchimedean (ClassicalReflection.Tower.base F) m)
    (Y : Parameter.LRep .nonarchimedean (ClassicalReflection.Tower.base F) r)
    (P : Pair.{u,v} F (baseExtension F))
    (he : Nonempty (WeilDeligneRepresentation.Equiv P
      (Parameter.artinFactorPair.{u,v} F (baseExtension F) (ClassicalReflection.mixedL X Y))))
    (hz : ∀ a ∈ A, a l = 0) (h : DifferenceLabels A B s)
    (ha : IndexedDiagonal (X.val (w⁻¹,1)) (fun i : ↥A => ((τ i.val).toMul : ℂ)))
    (hb : IndexedDiagonal (Y.val (w⁻¹,1)) (fun i : ↥B => ((τ i.val).toMul : ℂ) *
      (SignedOrbit.character η (decide (0 < i.val l)) w⁻¹ : ℂ))) :
    DiagonalOn (P.representation w) s (fun j => ((τ j.val).toMul : ℂ) *
      (SignedOrbit.character η (decide (j.val l < 0)) w : ℂ)) := by
  obtain ⟨f,C,U,hX,hu,hd⟩ := ha
  obtain ⟨g,D,V,hY,hv,hd'⟩ := hb
  obtain ⟨j,hj⟩ := even_difference h f g
  obtain ⟨q,R,S,hZ,hS,hD⟩ :=
    (classicalBlockDiagonals (w⁻¹,1) X C U hX hu).2.1 Y D V hY hv
  refine padicSignedArtin F e (baseExtension F) w hw _ P he _ _
    ⟨q.trans j, R, S, hZ, hS, ?_⟩
  intro i
  simp only [hD, hd, hd', Equiv.trans_apply, hj, map_sub, toMul_sub,
    div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, Pi.sub_apply,
    hz _ (f _).property, zero_sub, neg_lt_zero, map_inv, mul_inv_rev, inv_inv]
  ring

end ArtinBlocks

open ArtinBlocks

/-- Form the pinned representation from the diagram signs on each returning fibre. -/
theorem padicEvenBlocks : PadicEvenBlocksStatement.{u,v} := by
  intro p _ F e ψ w hw S hS n L l hL hg P hP X pair hp hc ho τ ht
  have hsq : S.sign ^ 2 = 1 := by
    cases S with
    | split => exact (hS rfl).elim
    | quadratic _ _ _ _ hs _ => exact hs
  have hret (β : Weight n) (hβ : β ∈ P.returning) : β ∈ positiveWeights L := by
    rw [← hP]
    exact (Finset.mem_filter.mp hβ).2.1
  have hdata (β : Weight n) (hβ : β ∈ P.returning) :
      Nonempty (WeilDeligneRepresentation.Equiv (pair β).dual (pair (-β))) ∧
      DiagonalOn ((pair β).representation w) (lines L β) (fun j => ((τ j.val).toMul : ℂ) *
        (SignedOrbit.character S.sign (decide (j.val l < 0)) w : ℂ)) := by
    obtain ⟨hn, hr, χ, hχ, χ', hχ', rfl, ⟨i, hi, hi'⟩, hd, hq⟩ :=
      classicalCorootLabels L (by decide) hL β (hret β hβ)
    constructor
    · apply (padicBlockDuality F).2.2 L X pair hp χ hχ χ' hχ' hn hr
      intro he
      rw [he, hi']
      exact ho i hi
    have hz (a) (ha : a ∈ standardLines L χ) : a l = 0 := even_zero hL hg hi hi' ha
    have ha : IndexedDiagonal ((X χ).2.val (w⁻¹,1))
        (fun j : ↥(standardLines L χ) => ((τ j.val).toMul : ℂ)) := by
      have hh (j : ↥(standardLines L χ)) : j.val l = 0 := hz _ j.property
      simpa [hh,SignedOrbit.character] using ht χ hχ
    by_cases opp : χ' = -χ
    · have hzero (j : ↥(lines L (χ - χ'))) : j.val l = 0 := by
        obtain ⟨a,ha,b,hb,_,he⟩ := (hq opp).2.1 _ j.property
        rw [← he, Pi.add_apply, hz _ ha, hz _ hb, add_zero]
      simp [hzero, SignedOrbit.character]
      exact padicBlockWeights F e w hw L X pair hp χ hχ χ' hχ' hn hr τ
        (standardLines L χ) (standardLines L χ') ha (fun h => (h opp).elim) hq
    · exact even_mixed F e w hw S.sign τ (X χ).2 (X χ').2 _
        ((hp χ hχ χ' hχ' hn hr).1 opp) hz (hd opp) ha (ht χ' hχ')
  have hpin (β : Weight n) : ∃ R : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F (baseExtension F)),
      R.IsContinuous ∧ (β ∈ P.returning → RootBasis L S.sign β R ∧
        PadicLift.LeviPart w (pair β) R τ (lines L β)) := by
    by_cases hβ : β ∈ P.returning
    · obtain ⟨R,hc',hb,hm⟩ := quadraticRootBasis S.sign hsq L β _ (even_signs hL hg β) w
        ((pair β).representation w) τ (hdata β hβ).2
      exact ⟨R,hc',fun _ => ⟨hb,hm⟩⟩
    · exact ⟨(pair β).toFiniteRepresentation,hc β,fun h => (hβ h).elim⟩
  choose R hR using hpin
  let J : PadicClassical.Parameter.{u,v} ψ w L P := {
    splitting := S
    split := fun h => (hS h).elim
    pair := pair
    cont := hc
    opposite := fun β hβ => (hdata β hβ).1
    torus := τ
    pinned := R
    continuous := fun β => (hR β).1
    basis := fun β hβ => ((hR β).2 hβ).1
    levi := fun β hβ => ((hR β).2 hβ).2 }
  exact ⟨J, rfl, rfl, rfl⟩

end Langlands.Endoscopy.GenericIntertwining
