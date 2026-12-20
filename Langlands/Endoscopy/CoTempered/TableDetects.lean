import Langlands.Endoscopy.CoTempered.TableOccurs
import Langlands.Endoscopy.CoTempered.FirstWitnessSpectrum
import Langlands.Representation.Filtration.SimpleMapMultiplicityDetectionProof
import Langlands.Representation.Tensor.ExternalSubrepresentation
import Langlands.Representation.Clifford.IrreduciblePullback

/-! # Actual Jacquet operators of a packet table detect the first derivative

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Definition C.2.1 and the proof of
Lemma 7.2.3, p. 125. For Jacquet operators that count actual Jordan–Hölder multiplicities
(`TableJacquetData.Actual`), the coefficient vector of `jac ρ d` at a table label is nonzero
exactly when `ρ₀|det|^x ⊠ τ`, `x = (d - 1) / 2`, occurs in the normalized Jacquet module of the
model along a maximal proper parabolic. This gives `JacquetSpectrum.DetectsFirst` for the table
spectrum.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical TensorProduct

universe t v k i g r o w u

section Tensor
variable {K₀ : Type*} [Field K₀] {G₀ : Type*} [Monoid G₀]

/-- The right factor of an irreducible tensor product is irreducible. -/
theorem isIrreducible_right_of_tprod (A B : Rep K₀ G₀)
    (h : (Representation.tprod B.ρ A.ρ).IsIrreducible) : A.ρ.IsIrreducible := by
  have := h
  have : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    have hz : ∀ z : B ⊗[K₀] A, z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul b a => rw [Subsingleton.elim b 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    refine (bot_ne_top : (⊥ : Subrepresentation (Representation.tprod B.ρ A.ρ)) ≠ ⊤)
      (top_le_iff.mp fun z _ => ?_)
    change z ∈ (⊥ : Submodule K₀ (B ⊗[K₀] A))
    rw [Submodule.mem_bot]
    exact hz z
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun he => bot_ne_top (by
        rw [← TensorFiltration.leftTensorImage_bot (A := A) B, he,
          TensorFiltration.leftTensorImage_top])⟩
      eq_bot_or_eq_top := fun S => by
        rcases IsSimpleOrder.eq_bot_or_eq_top (TensorFiltration.leftTensorImage B S) with h1 | h1
        · exact Or.inl (le_antisymm ((TensorFiltration.leftTensorImage_le_iff B S ⊥).mp
            (h1.trans (TensorFiltration.leftTensorImage_bot B).symm).le) bot_le)
        · exact Or.inr (le_antisymm le_top ((TensorFiltration.leftTensorImage_le_iff B ⊤ S).mp
            ((TensorFiltration.leftTensorImage_top B).trans h1.symm).le)) }

end Tensor

section Twist
variable {E : Type u} [Field E]

/-- Two twists by the same `|det|^s` of isomorphic representations are isomorphic. -/
theorem IsDetTwist.nonempty_equiv {T : LocalFieldData E} {n : ℕ}
    {V V₀ X X₀ : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X₀] [Module ℂ X₀]
    {ρ : Representation ℂ (GeneralLinear n E) V} {ρ₀ : Representation ℂ (GeneralLinear n E) V₀}
    {σ : Representation ℂ (GeneralLinear n E) X} {σ₀ : Representation ℂ (GeneralLinear n E) X₀}
    {s : ℝ} (h : IsDetTwist T ρ ρ₀ s) (h' : IsDetTwist T σ σ₀ s) (f : ρ₀.Equiv σ₀) :
    Nonempty (ρ.Equiv σ) := by
  obtain ⟨e₁, he₁⟩ := h
  obtain ⟨e₂, he₂⟩ := h'
  refine ⟨Representation.Equiv.mk (e₁.symm.trans (f.toLinearEquiv.trans e₂)) fun g => ?_⟩
  ext v
  obtain ⟨v₀, rfl⟩ := e₁.surjective v
  have hf : f.toLinearEquiv (ρ₀ g v₀) = σ₀ g (f.toLinearEquiv v₀) :=
    LinearMap.congr_fun (f.isIntertwining' g) v₀
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he₁, he₂, map_smul, hf]

end Twist

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}

/-- The irreducible smooth representations of the groups of a packet table are admissible. -/
def TableAdmissible (B : PacketTable.{t,v,k,i,g,r,o} K) : Prop :=
  ∀ (H : B.C.G) (τ : SmoothRep.{0,g,r} ℂ (B.Y.group H).X), τ.IsIrreducible →
    IsAdmissible τ.representation

namespace TableJacquetData
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)

/-- The maximal proper parabolics of `C` on the group of `H` are exactly the parabolics of
`levi` at `H` of positive rank, with the same Levi decompositions. -/
structure LeviMatch (H : B.C.G) (C : ClassicalParabolics E (B.Y.group H).X) : Prop where
  maximal : ∀ n H' (P : TableLevi B E H H' n) (hn : 0 < n), D.levi H n H' = some P →
    ∃ h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) P.P, C.levi P.P h = P.toClassicalLevi hn
  table : ∀ Q (h : Maximal (fun Q => Q ∈ C.parabolic ∧ Q ≠ ⊤) Q),
    ∃ (n : ℕ) (H' : B.C.G) (P : TableLevi B E H H' n) (hn : 0 < n), D.levi H n H' = some P ∧
      P.P = Q ∧ HEq (C.levi Q h) (P.toClassicalLevi hn)

/-- The representations attached to a class `ρ` live on `GL_{rank ρ}`, `rank ρ > 0`, and are
unique up to isomorphism. -/
structure AttachedRank (attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop) :
    Prop where
  pos : ∀ ρ, 0 < D.rank ρ
  rank : ∀ ρ n (ρ₀ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)), attached ρ n ρ₀ → n = D.rank ρ
  unique : ∀ ρ n (ρ₀ ρ₁ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)), attached ρ n ρ₀ →
    attached ρ n ρ₁ → Nonempty (ρ₀.representation.Equiv ρ₁.representation)

variable {D}

/-- An occurrence of `ρ₀|det|^x ⊠ τ` along a parabolic of `levi` gives a positive coefficient
of the actual Jacquet operator. -/
theorem jac_ne_zero_of_occursTwist {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}
    (hj : D.Actual jac) {T : LocalFieldData E}
    {attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop}
    (hseg : D.SegAttached T attached) (hatt : D.AttachedRank attached)
    (hadm : TableAdmissible B) (x : TableIrr B) (ρ : W) (d : ℕ) {n : ℕ} {H' : B.C.G}
    (P : TableLevi B E x.1 H' n) (hn : 0 < n) (hP : D.levi x.1 n H' = some P)
    (L : ClassicalLevi E P.P) (he : L = P.toClassicalLevi hn)
    (hocc : L.OccursTwist T ((B.Y.group x.1).model x.2) (attached ρ L.k)
      (((d : ℝ) - 1) / 2)) :
    jac ρ d (Finsupp.single x 1) ≠ 0 := by
  subst he
  obtain ⟨ρ', ρ₀', τ, -, -, -, h4, h5, hocc⟩ := hocc
  obtain rfl := hatt.rank ρ n ρ₀' h4
  obtain ⟨ρ₀, -, -, -, g4, g5⟩ := hseg ρ d
  obtain ⟨eρ⟩ := IsDetTwist.nonempty_equiv h5 g5 (hatt.unique ρ _ ρ₀' ρ₀ h4 g4).some
  obtain ⟨hirr, S, f, hf⟩ := hocc
  -- the factor `τ` of the irreducible external tensor product is irreducible
  have hτ : τ.IsIrreducible := by
    have h1 := FiniteRepresentation.SplitDegree.isIrreducible_of_comp _ _ hirr
    have h2 := isIrreducible_right_of_tprod
      (Rep.of (τ.representation.comp
        (MonoidHom.snd (GeneralLinear (D.rank ρ) E) (B.Y.group H').X)))
      (Rep.of (ρ'.representation.comp
        (MonoidHom.fst (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))) h1
    exact FiniteRepresentation.SplitDegree.isIrreducible_of_comp _ _ h2
  -- its class in the table
  let c := SmoothRep.irreducibleIsoClass τ hτ
  have hm : (c.exists_eq.choose).IsIrreducible := c.exists_eq.choose_spec.choose
  let u' : B.S.Irr H' := ⟨c, hadm H' _ hm⟩
  obtain ⟨eτ'⟩ := (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hm hτ).mp
    c.exists_eq.choose_spec.choose_spec
  let eτ := eτ'.symm
  -- the actual count at the class
  have hcnt : P.Multiplicity ((B.Y.group x.1).model x.2) (D.seg ρ d) ((B.Y.group H').model u')
      (jac ρ d (Finsupp.single x 1) ⟨H', u'⟩) := by
    have h := hj ρ d x ⟨H', u'⟩
    unfold Count at h
    dsimp only at h
    rw [hP] at h
    exact h
  unfold TableLevi.Multiplicity at hcnt
  dsimp only at hcnt
  -- the occurring tensor product is the tensor product of the table models
  let Tm := (Representation.tprod ((D.seg ρ d).representation.comp
      (MonoidHom.fst (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))
    (((B.Y.group H').model u').representation.comp
      (MonoidHom.snd (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))).comp P.equiv.toMonoidHom
  let fρ : Representation.IntertwiningMap (ρ'.representation.comp
      (MonoidHom.fst (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))
      ((D.seg ρ d).representation.comp
        (MonoidHom.fst (GeneralLinear (D.rank ρ) E) (B.Y.group H').X)) :=
    ⟨eρ.toLinearMap, fun g => eρ.isIntertwining' g.1⟩
  let fτ : Representation.IntertwiningMap (τ.representation.comp
      (MonoidHom.snd (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))
      (((B.Y.group H').model u').representation.comp
        (MonoidHom.snd (GeneralLinear (D.rank ρ) E) (B.Y.group H').X)) :=
    ⟨eτ.toLinearMap, fun g => eτ.isIntertwining' g.2⟩
  let F := fρ.tensor fτ
  let F' : Representation.IntertwiningMap ((Representation.tprod (ρ'.representation.comp
      (MonoidHom.fst (GeneralLinear (D.rank ρ) E) (B.Y.group H').X))
    (τ.representation.comp (MonoidHom.snd (GeneralLinear (D.rank ρ) E)
      (B.Y.group H').X))).comp P.equiv.toMonoidHom) Tm :=
    ⟨F.toLinearMap, fun m => F.isIntertwining' (P.equiv m)⟩
  have hF : Function.Bijective F' :=
    TensorProduct.map_bijective eρ.toLinearEquiv.bijective eτ.toLinearEquiv.bijective
  have hT : Representation.IsIrreducible Tm :=
    LengthTwo.isIrreducible_of_equiv (Representation.IntertwiningMap.ofBijective F' hF) hirr
  let gmap : (Rep.of S.toRepresentation).ρ.IntertwiningMap (Rep.of Tm).ρ := F'.comp f
  have hne : ∃ s, gmap.toLinearMap s ≠ 0 := by
    by_contra hz
    push Not at hz
    have := hT
    refine (bot_ne_top : (⊥ : Subrepresentation Tm) ≠ ⊤) (top_le_iff.mp fun w _ => ?_)
    obtain ⟨y, rfl⟩ := hF.2 w
    obtain ⟨s, rfl⟩ := hf y
    change F' (f s) ∈ (⊥ : Submodule ℂ _)
    rw [Submodule.mem_bot]
    exact hz s
  let := LocalGroup.isNonarchimedean (B.Y.group x.1)
  let Jm := (normalizedJacquetFunctor P.U P.M P.closed P.decomp.levi_le_normalizer).obj
    ((B.Y.group x.1).model x.2)
  obtain ⟨m, -, hpos, hle⟩ := jordanHolderSubobjectSimpleMapDetection ℂ P.M Jm.obj
    (Rep.of S.toRepresentation) (Rep.of Tm) hT
    ⟨S.toSubmodule.subtype, fun g => LinearMap.ext fun _ => rfl⟩ Subtype.val_injective _ hcnt
    (Or.inr ⟨gmap, fun hg0 => by
      obtain ⟨s, hs⟩ := hne
      apply hs
      rw [hg0]
      rfl⟩)
  intro h0
  rw [h0] at hle
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hle
  omega

/-- When the maximal proper parabolics of `C` match the parabolics of `levi`, the coefficient
vector of `x` under the actual Jacquet operator `jac ρ d` is nonzero exactly when
`ρ₀|det|^x ⊠ τ`, `x = (d - 1) / 2`, occurs along a maximal proper parabolic of `C`. -/
theorem jac_ne_zero_iff {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}
    (hj : D.Actual jac) {T : LocalFieldData E}
    {attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop}
    (hseg : D.SegAttached T attached) (hatt : D.AttachedRank attached)
    (hadm : TableAdmissible B) (x : TableIrr B)
    {C : ClassicalParabolics E (B.Y.group x.1).X} (hC : D.LeviMatch x.1 C) (ρ : W) (d : ℕ) :
    jac ρ d (Finsupp.single x 1) ≠ 0 ↔
      C.OccursTwist T ((B.Y.group x.1).model x.2) (attached ρ) (((d : ℝ) - 1) / 2) := by
  constructor
  · intro h
    obtain ⟨u', hu'⟩ := Finsupp.ne_iff.mp h
    obtain ⟨P, hP, hocc⟩ := D.exists_occurs_of_coeff_pos hj (hatt.pos ρ)
      (Nat.pos_of_ne_zero hu')
    obtain ⟨hmax, he⟩ := hC.maximal _ _ P (hatt.pos ρ) hP
    obtain ⟨ρ₀, g1, g2, g3, g4, g5⟩ := hseg ρ d
    refine ⟨P.P, hmax, ?_⟩
    rw [he]
    exact ⟨D.seg ρ d, ρ₀, (B.Y.group u'.1).model u'.2, g1, g2, g3, g4, g5, hocc⟩
  · rintro ⟨Q, h, hocc⟩
    obtain ⟨n, H', P, hn, hP, rfl, he⟩ := hC.table Q h
    exact jac_ne_zero_of_occursTwist hj hseg hatt hadm x ρ d P hn hP (C.levi P.P h)
      (eq_of_heq he) hocc

/-- The actual Jacquet operators of `D` detect the first derivative on the spectrum of the
table: `JacquetSpectrum.DetectsFirst` holds at every occurrence `z`, for the actual model of
its label. -/
theorem detectsFirst {L : TableLabels B W} (hcode : Function.Injective (TableOcc.code (B := B)))
    {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} (hj : D.Actual jac) {T : LocalFieldData E}
    {attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop}
    (hseg : D.SegAttached T attached) (hatt : D.AttachedRank attached)
    (hadm : TableAdmissible B) (z : TableOcc B)
    {C : ClassicalParabolics E (B.Y.group z.code.1).X} (hC : D.LeviMatch z.code.1 C) :
    (tableSpectrum B L hcode jac).DetectsFirst z C T attached
      ((B.Y.group z.code.1).model z.code.2) :=
  fun ρ d _ _ => jac_ne_zero_iff hj hseg hatt hadm z.code hC ρ d

end TableJacquetData

end Langlands.Endoscopy.CoTempered
