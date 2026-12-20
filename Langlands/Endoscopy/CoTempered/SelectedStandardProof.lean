import Langlands.Endoscopy.CoTempered.SelectedStandard
import Langlands.Representation.Filtration.MultiplicityAdditivityProof
import Langlands.Representation.Filtration.MultiplicityIndependenceProof
import Langlands.Representation.Filtration.MultiplicityTransportProof
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof

/-! # Proof of AGIKMS Lemma 6.4.3 for the selected standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped TensorProduct

namespace SelectedStandardProof

universe uG uA uB uT

section Counts
variable {G : Type uG} [Monoid G]

/-- Supplied counts are monotone along an injective intertwining map. -/
theorem count_le_of_injective {A : Rep.{uA} ℂ G} {B : Rep.{uB} ℂ G} {τ : Rep.{uT} ℂ G}
    (i : A.ρ.IntertwiningMap B.ρ) (hi : Function.Injective i) {a b : ℕ}
    (hA : HasJordanHolderMultiplicity A τ a) (hB : HasJordanHolderMultiplicity B τ b) :
    a ≤ b := by
  let W : Submodule ℂ B := LinearMap.range i.toLinearMap
  have hW : ∀ g, W ≤ W.comap (B.ρ g) := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨A.ρ g v, Representation.IntertwiningMap.isIntertwining _ _ i g v⟩
  let Q : Rep.{uB} ℂ G := Rep.of (B.ρ.quotient W hW)
  let qQ : B.ρ.IntertwiningMap Q.ρ :=
    { toLinearMap := W.mkQ
      isIntertwining' := fun _ => rfl }
  obtain ⟨a', c, ha', -, hac⟩ :=
    jordanHolderShortExactDecomposition ℂ G A B Q τ i qQ hi (W.mkQ_surjective)
      (Submodule.ker_mkQ W).symm b hB
  rw [hA.unique ha']
  omega

/-- An irreducible representation occurs once in itself. -/
theorem count_self {A : Rep.{uA} ℂ G} {τ : Rep.{uT} ℂ G}
    (hA : Representation.IsIrreducible A.ρ) (e : A.ρ.Equiv τ.ρ) :
    HasJordanHolderMultiplicity A τ 1 :=
  (irreducibleMultiplicity.2 ℂ G A τ hA 1).mpr (Or.inl ⟨⟨e⟩, rfl⟩)

/-- The inclusion of one subrepresentation in a larger one. -/
def inclusion {V : Type uA} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {N K : Subrepresentation ρ} (h : N ≤ K) :
    (Rep.of N.toRepresentation).ρ.IntertwiningMap (Rep.of K.toRepresentation).ρ :=
  { toLinearMap := Submodule.inclusion (fun _ hx => h hx)
    isIntertwining' := fun _ => rfl }

theorem inclusion_injective {V : Type uA} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {N K : Subrepresentation ρ} (h : N ≤ K) :
    Function.Injective (inclusion h) :=
  Submodule.inclusion_injective (fun _ hx => h hx)

/-- If `τ` occurs once in `ρ` and the kernel of `q` contains every proper
subrepresentation of `ρ` but has multiplicity zero for `τ`, then `τ` occurs
once in the range of every nonzero intertwining map out of `ρ`. -/
theorem range_count_one {V : Type uA} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {W : Type uB} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G W} {τ : Rep.{uT} ℂ G} (q : ρ.IntertwiningMap σ)
    (hq : ∀ N : Subrepresentation ρ, N ≠ ⊤ → N ≤ q.ker)
    (h0 : HasJordanHolderMultiplicity (Rep.of q.ker.toRepresentation) τ 0)
    (h1 : HasJordanHolderMultiplicity (Rep.of ρ) τ 1)
    {X : Type uA} [AddCommGroup X] [Module ℂ X] {ξ : Representation ℂ G X}
    (f : ρ.IntertwiningMap ξ) (hf : ∃ v, f v ≠ 0) :
    HasJordanHolderMultiplicity (Rep.of f.range.toRepresentation) τ 1 := by
  have hN : f.ker ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := hf
    have : v ∈ f.ker := by rw [h]; trivial
    exact hv this
  let iN : (Rep.of f.ker.toRepresentation).ρ.IntertwiningMap (Rep.of ρ).ρ :=
    { toLinearMap := f.ker.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  let qR : (Rep.of ρ).ρ.IntertwiningMap (Rep.of f.range.toRepresentation).ρ :=
    { toLinearMap := f.toLinearMap.rangeRestrict
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ f g v) }
  obtain ⟨a, c, ha, hc, hac⟩ :=
    jordanHolderShortExactDecomposition ℂ G (Rep.of f.ker.toRepresentation) (Rep.of ρ)
      (Rep.of f.range.toRepresentation) τ iN qR (Submodule.injective_subtype _)
      (LinearMap.surjective_rangeRestrict _)
      (by
        change LinearMap.range f.ker.toSubmodule.subtype = LinearMap.ker f.toLinearMap.rangeRestrict
        rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
        rfl) 1 h1
  have hle := count_le_of_injective (inclusion (hq _ hN)) (inclusion_injective _) ha h0
  have : c = 1 := by omega
  rwa [this] at hc

end Counts

end SelectedStandardProof

namespace StarMaps.TopStages
variable {D : StarData} {M : StarMaps D} (T : M.TopStages)

/-- On the selected standard module the top operator is the scalar by which the
middle operator acts on `τ`, once the general linear operator is the identity. -/
theorem top_into (c : ℂ) (hgl : T.glOp = 1)
    (hmid : ∀ x, T.midOp (T.ι x) = c • T.ι x) (v : D.std.Sec) :
    M.top (M.into v) = c • M.into v := by
  apply T.faithful
  funext x
  rw [T.viewTop, T.viewInto, map_smul, Pi.smul_apply, T.viewInto, hgl]
  induction T.viewStd v x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, Module.End.one_apply,
      Representation.IntertwiningMap.toLinearMap_apply, hmid, TensorProduct.tmul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

end StarMaps.TopStages

universe u g r i o y

open SelectedStandardProof in
/-- AGIKMS Lemma 6.4.3 for the selected standard module. -/
theorem selectedStandard : SelectedStandardStatement.{u,g,r,i,o,y} := by
  intro D M C hv hLP hnz h1 hS htr T hgl hev hodd
  refine ⟨?_, fun v => ?_⟩
  swap
  · split_ifs with hb
    · exact T.top_into 1 hgl (fun x => by rw [hev hb]; simp) v
    · exact T.top_into _ hgl (hodd hb) v
  -- the image
  have hπ : Representation.IsIrreducible D.π.representation :=
    (D.ambient.packet.label D.ambient.occ).val.exists_eq.choose_spec.choose
  obtain ⟨q, hqs, hqk⟩ := hLP
  let πR : Rep ℂ D.G := Rep.of D.π.representation
  have hππ : HasJordanHolderMultiplicity πR D.π.obj 1 :=
    count_self hπ (Representation.Equiv.refl _)
  -- the kernel of the Langlands quotient map has count zero
  have hker : HasJordanHolderMultiplicity (Rep.of q.ker.toRepresentation) D.π.obj 0 := by
    let iK : (Rep.of q.ker.toRepresentation).ρ.IntertwiningMap (Rep.of D.std.act).ρ :=
      { toLinearMap := q.ker.toSubmodule.subtype
        isIntertwining' := fun _ => rfl }
    obtain ⟨a, c, ha, hc, hac⟩ :=
      jordanHolderShortExactDecomposition ℂ D.G (Rep.of q.ker.toRepresentation)
        (Rep.of D.std.act) πR D.π.obj iK q (Submodule.injective_subtype _) hqs
        (Submodule.range_subtype _) 1 h1
    have := hc.unique hππ
    have ha0 : a = 0 := by omega
    rwa [ha0] at ha
  -- the top induction has count one
  obtain ⟨S, hSc, hS0⟩ := hS
  have hdis : ∀ x, x ∈ M.into.range → x ∈ S → x = 0 := by
    intro x hx₁ hx₂
    have hx : x ∈ M.into.range ⊓ S := ⟨hx₁, hx₂⟩
    rw [hSc.inf_eq_bot] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  have hsup : ∀ x, ∃ a ∈ LinearMap.range M.into.toLinearMap, ∃ b ∈ S.toSubmodule,
      a + b = x := by
    intro x
    have hx : x ∈ (M.into.range ⊔ S).toSubmodule := by
      rw [hSc.sup_eq_top]
      exact Submodule.mem_top
    rw [Subrepresentation.toSubmodule_sup] at hx
    exact Submodule.mem_sup.mp hx
  let mk : (Rep.of M.P₂.act).ρ.IntertwiningMap (Rep.of S.quotient).ρ :=
    { toLinearMap := S.toSubmodule.mkQ
      isIntertwining' := fun _ => rfl }
  let φ : D.std.act.IntertwiningMap S.quotient := mk.comp M.into
  have hφ : Function.Bijective φ := by
    constructor
    · intro v w hvw
      apply M.injective
      have h' : M.into v - M.into w ∈ S.toSubmodule := by
        rw [← Submodule.Quotient.eq]
        exact hvw
      have := hdis (M.into v - M.into w) ⟨v - w, map_sub M.into v w⟩ h'
      exact sub_eq_zero.mp this
    · intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨a, ⟨v, rfl⟩, b, hb, hab⟩ := hsup x
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk (M.into v) = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq, ← hab]
      simpa using S.toSubmodule.neg_mem hb
  have hquot : HasJordanHolderMultiplicity (Rep.of S.quotient) D.π.obj 1 :=
    (equivJordanHolderMultiplicityTransport ℂ D.G (Rep.of D.std.act) (Rep.of S.quotient)
      D.π.obj D.π.obj (Representation.IntertwiningMap.ofBijective φ hφ)
      (Representation.Equiv.refl _) 1).mp h1
  have hP₂ : HasJordanHolderMultiplicity (Rep.of M.P₂.act) D.π.obj 1 := by
    let iS : (Rep.of S.toRepresentation).ρ.IntertwiningMap (Rep.of M.P₂.act).ρ :=
      { toLinearMap := S.toSubmodule.subtype
        isIntertwining' := fun _ => rfl }
    simpa using jordanHolderShortExactAdditivity ℂ D.G (Rep.of S.toRepresentation)
      (Rep.of M.P₂.act) (Rep.of S.quotient) D.π.obj iS mk (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (by rw [Submodule.range_subtype]; exact
        (Submodule.ker_mkQ _).symm) 0 1 hS0 hquot
  have hP₁ := htr 1 hP₂
  -- the kernel of the quotient onto the maximal induction has count zero
  have hK : HasJordanHolderMultiplicity (Rep.of C.quotient.ker.toRepresentation)
      D.π.obj 0 := by
    let iK : (Rep.of C.quotient.ker.toRepresentation).ρ.IntertwiningMap
        (Rep.of C.P₁.act).ρ :=
      { toLinearMap := C.quotient.ker.toSubmodule.subtype
        isIntertwining' := fun _ => rfl }
    obtain ⟨a, c, ha, hc, hac⟩ :=
      jordanHolderShortExactDecomposition ℂ D.G (Rep.of C.quotient.ker.toRepresentation)
        (Rep.of C.P₁.act) (Rep.of D.I.act) D.π.obj iK C.quotient
        (Submodule.injective_subtype _) C.onto (Submodule.range_subtype _) 1 hP₁
    have := count_le_of_injective (A := πR) (B := Rep.of D.I.act) D.incl D.injective hππ hc
    have ha0 : a = 0 := by omega
    rwa [ha0] at ha
  have hI : HasJordanHolderMultiplicity (Rep.of D.I.act) D.π.obj 1 := by
    let iK : (Rep.of C.quotient.ker.toRepresentation).ρ.IntertwiningMap
        (Rep.of C.P₁.act).ρ :=
      { toLinearMap := C.quotient.ker.toSubmodule.subtype
        isIntertwining' := fun _ => rfl }
    obtain ⟨a, c, ha, hc, hac⟩ :=
      jordanHolderShortExactDecomposition ℂ D.G (Rep.of C.quotient.ker.toRepresentation)
        (Rep.of C.P₁.act) (Rep.of D.I.act) D.π.obj iK C.quotient
        (Submodule.injective_subtype _) C.onto (Submodule.range_subtype _) 1 hP₁
    have := ha.unique hK
    have hc1 : c = 1 := by omega
    rwa [hc1] at hc
  -- the complement of the distinguished copy has count zero
  obtain ⟨rr, hr⟩ := D.retract
  have hrs : Function.Surjective rr := hr.surjective
  have hKr : HasJordanHolderMultiplicity (Rep.of rr.ker.toRepresentation) D.π.obj 0 := by
    let iK : (Rep.of rr.ker.toRepresentation).ρ.IntertwiningMap (Rep.of D.I.act).ρ :=
      { toLinearMap := rr.ker.toSubmodule.subtype
        isIntertwining' := fun _ => rfl }
    obtain ⟨a, c, ha, hc, hac⟩ :=
      jordanHolderShortExactDecomposition ℂ D.G (Rep.of rr.ker.toRepresentation)
        (Rep.of D.I.act) πR D.π.obj iK rr (Submodule.injective_subtype _) hrs
        (Submodule.range_subtype _) 1 hI
    have := hc.unique hππ
    have ha0 : a = 0 := by omega
    rwa [ha0] at ha
  -- the composite
  let Φ : D.std.act.IntertwiningMap D.I.act := C.quotient.comp (C.reorder.comp M.into)
  have hΦ : ∀ v, M.vertical (M.into v) = Φ v := by
    intro v
    rw [hv]
    rfl
  have hΦ0 : ∃ v, Φ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let R : D.std.act.IntertwiningMap C.P₁.act := C.reorder.comp M.into
    have hR := range_count_one q hqk hker h1 R hnz
    have hle : R.range ≤ C.quotient.ker := by
      rintro _ ⟨v, rfl⟩
      exact hcon v
    have := count_le_of_injective (inclusion hle) (inclusion_injective hle) hR hK
    omega
  have hsplit : ∀ v, Φ v = D.incl (rr (Φ v)) := by
    by_contra hcon
    push Not at hcon
    let Φ₂ : D.std.act.IntertwiningMap D.I.act := Φ - D.incl.comp (rr.comp Φ)
    have hne : ∃ v, Φ₂ v ≠ 0 := by
      obtain ⟨v, hv⟩ := hcon
      exact ⟨v, sub_ne_zero.mpr hv⟩
    have hR := range_count_one q hqk hker h1 Φ₂ hne
    have hle : Φ₂.range ≤ rr.ker := by
      rintro _ ⟨v, rfl⟩
      change rr (Φ v - D.incl (rr (Φ v))) = 0
      rw [map_sub, hr, sub_self]
    have := count_le_of_injective (inclusion hle) (inclusion_injective hle) hR hKr
    omega
  have hne : (rr.comp Φ).range ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hΦ0
    intro h
    have : rr (Φ v) ∈ (rr.comp Φ).range := ⟨v, rfl⟩
    rw [h] at this
    have h0 : rr (Φ v) = 0 := (Submodule.mem_bot ℂ).mp this
    exact hv (by rw [hsplit v, h0, map_zero])
  have htop := (hπ.eq_bot_or_eq_top (rr.comp Φ).range).resolve_left hne
  have hsurj : Function.Surjective (rr.comp Φ) := by
    intro x
    have : x ∈ (rr.comp Φ).range := by rw [htop]; exact Submodule.mem_top
    exact this
  have hfun : (⇑M.vertical ∘ ⇑M.into) = ⇑D.incl ∘ ⇑(rr.comp Φ) := by
    funext v
    exact (hΦ v).trans (hsplit v)
  rw [hfun]
  exact hsurj.range_comp _

end Langlands.Endoscopy.CoTempered
