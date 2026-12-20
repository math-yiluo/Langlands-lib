import Langlands.LinearAlgebra.InvariantsLocalizationProof
import Langlands.Ngo.Counting.CoverDescent
import Langlands.Ngo.Counting.EtaleTransferCompact
import Langlands.Ngo.Counting.EquivariantInductionProof
import Langlands.AlgebraicGeometry.SmoothReducedBase

/-! # Descent for compact support groups by localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme Langlands.LinearAlgebra

universe u

namespace CoverDescent

variable {Γ : Type u} [Group Γ]

private lemma oneHom {C : Type*} [Category C] {Y : C} (ρ : Γ → (Y ≅ Y))
    (mul : ∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom) :
    (ρ 1).hom = 𝟙 Y := by
  apply (cancel_epi (ρ 1).hom).mp
  rw [mul, one_mul, Category.comp_id]

/-- Pull back the deck transformations and the local covering condition. -/
private lemma restrictAction {S : Scheme.{u}} {X Y U V : Over S}
    {r : Y ⟶ X} {j : U ⟶ X} {p : V ⟶ Y} {s : V ⟶ U} (pb : IsPullback p s r j)
    (ρ : Γ → (Y ≅ Y)) (w : ∀ a, (ρ a).hom ≫ r = r)
    (mul : ∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom)
    (gal : ProEtale.IsGaloisAction r.left (fun a ↦ (ρ a).hom.left)) :
    ∃ σ : Γ → (V ≅ V),
      (∀ a, (σ a).hom ≫ p = p ≫ (ρ a).hom) ∧
      (∀ a, (σ a).hom ≫ s = s) ∧
      (∀ a b, (σ a).hom ≫ (σ b).hom = (σ (a * b)).hom) ∧
      ProEtale.IsGaloisAction s.left (fun a ↦ (σ a).hom.left) := by
  let f (a : Γ) := pb.lift (p ≫ (ρ a).hom) s (by rw [Category.assoc, w, pb.w])
  have fp (a) : f a ≫ p = p ≫ (ρ a).hom := pb.lift_fst _ _ _
  have fs (a) : f a ≫ s = s := pb.lift_snd _ _ _
  have fmul (a b) : f a ≫ f b = f (a * b) := by
    apply pb.hom_ext
    · rw [Category.assoc, fp, ← Category.assoc, fp, Category.assoc, mul, fp]
    · rw [Category.assoc, fs, fs, fs]
  have fone : f 1 = 𝟙 V := by
    apply pb.hom_ext
    · rw [fp, oneHom ρ mul, Category.comp_id, Category.id_comp]
    · rw [fs, Category.id_comp]
  let σ (a : Γ) : V ≅ V := ⟨f a, f a⁻¹, by rw [fmul, mul_inv_cancel, fone],
    by rw [fmul, inv_mul_cancel, fone]⟩
  refine ⟨σ, fp, fs, fmul, ?_⟩
  have sq : IsPullback p.left s.left r.left j.left := pb.map (Over.forget S)
  intro T a b h
  obtain ⟨U, hU, he⟩ := gal T (a ≫ p.left) (b ≫ p.left) (by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, h, Category.assoc])
  refine ⟨U, hU, fun i ↦ ?_⟩
  have hp : (σ i).hom.left ≫ p.left = p.left ≫ (ρ i).hom.left :=
    congrArg (Over.forget S).map (fp i)
  have hs : (σ i).hom.left ≫ s.left = s.left := congrArg (Over.forget S).map (fs i)
  apply sq.hom_ext
  · simpa only [Category.assoc, hp] using he i
  · simp only [Category.assoc, hs, h]

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    {D : CompactExtension ℓ k} (T : D.EtalePullback)

/-- Induct on the base, allowing every cover and geometric action over it. -/
private def DescentAt (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] : Prop :=
  ∀ {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left]
    (Γ : Type u) [Group Γ] [Fintype Γ] (ρ : Γ → GeometricIso k Y),
    let h := (geometricBaseChange k (AlgebraicClosure k)).map r
    (∀ a, (ρ a).hom ≫ h = h) →
    (∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom) →
    ProEtale.IsGaloisAction h.left (fun a ↦ (ρ a).hom.left) →
    ∀ i, Function.Injective (T.map r i) ∧
      ∀ v, v ∈ LinearMap.range (T.map r i) ↔ ∀ a, D.pull Y (ρ a) i v = v

private def action (D : CompactExtension ℓ k) {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (ρ : Γ → GeometricIso k Y)
    (mul : ∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom) (i : ℤ) :
    Γ →* Module.End (PadicAlgCl ℓ) (D.H Y i) where
  toFun a := D.pull Y (ρ a) i
  map_one' := by
    have e : ρ 1 = Iso.refl _ := Iso.ext (oneHom ρ mul)
    rw [e, D.pull_refl]
  map_mul' a b := by
    have e : ρ (a * b) = ρ a ≪≫ ρ b := Iso.ext (mul a b).symm
    rw [e, D.pull_trans]

private lemma fixed {Y X : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (r : Y ⟶ X) [IsFinite r.left] [Etale r.left] [Surjective r.left]
    (y : GeometricIso k Y)
    (w : y.hom ≫ (geometricBaseChange k (AlgebraicClosure k)).map r =
      (geometricBaseChange k (AlgebraicClosure k)).map r) (i : ℤ) (v : D.H X i) :
    D.pull Y y i (T.map r i v) = T.map r i v := by
  have e := T.equivariant r y (Iso.refl _) (by rw [w, Iso.refl_hom, Category.comp_id]) i v
  rw [D.pull_refl] at e
  exact e.symm

private lemma separated [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] (hA : T.AgreesOnSeparated)
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] : DescentAt T X := by
  intro Y _ _ r _ _ _ Γ _ _ ρ h w mul gal i
  have : IsSeparated Y.hom := by rw [← Over.w r]; infer_instance
  have pb := (isPullback_geometricBaseChange_map_left (Ω := AlgebraicClosure k) r).flip
  have : IsFinite h.left := MorphismProperty.of_isPullback pb ‹IsFinite r.left›
  have : Etale h.left := MorphismProperty.of_isPullback pb ‹Etale r.left›
  have : Surjective h.left := MorphismProperty.of_isPullback pb ‹Surjective r.left›
  obtain ⟨inj, desc⟩ := EtaleTransfer.compactDescent ℓ h ρ w mul gal i
  obtain ⟨e, d, hm, hd⟩ := hA r i
  refine ⟨fun x y he ↦ e.injective (inj ?_), fun v ↦ ⟨?_, ?_⟩⟩
  · exact (hm x).symm.trans ((congrArg d he).trans (hm y))
  · rintro ⟨x, rfl⟩ a
    exact fixed T r (ρ a) (w a) i x
  · intro hv
    obtain ⟨z, hz⟩ := desc (d v) fun a ↦ (hd (ρ a) v).symm.trans (congrArg d (hv a))
    refine ⟨e.symm z, d.injective ?_⟩
    rw [hm, e.apply_symm_apply]
    exact hz

/-- The two base-changed covers give the outside terms in the comparison
of localization sequences. -/
private lemma step (hL : T.HasLocalization) (X U Z : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsReduced Z.left]
    (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j.left] [IsClosedImmersion i.left]
    (hr : Set.range i.left = (Set.range j.left)ᶜ)
    (hU : DescentAt T U) (hZ : DescentAt T Z) : DescentAt T X := by
  intro Y _ _ r _ _ _ Γ _ _ ρ h w mul gal
  let V := pullback r j
  let W := pullback r i
  let p : V ⟶ Y := pullback.fst r j
  let s : V ⟶ U := pullback.snd r j
  let q : W ⟶ Y := pullback.fst r i
  let t : W ⟶ Z := pullback.snd r i
  have pv : IsPullback p s r j := IsPullback.of_hasPullback r j
  have pw : IsPullback q t r i := IsPullback.of_hasPullback r i
  have sv : IsPullback p.left s.left r.left j.left := pv.map (Over.forget _)
  have sw : IsPullback q.left t.left r.left i.left := pw.map (Over.forget _)
  have : IsOpenImmersion p.left := MorphismProperty.of_isPullback sv.flip ‹IsOpenImmersion j.left›
  have : IsClosedImmersion q.left :=
    MorphismProperty.of_isPullback sw.flip ‹IsClosedImmersion i.left›
  have : IsFinite s.left := MorphismProperty.of_isPullback sv ‹IsFinite r.left›
  have : Etale s.left := MorphismProperty.of_isPullback sv ‹Etale r.left›
  have : Surjective s.left := MorphismProperty.of_isPullback sv ‹Surjective r.left›
  have : IsFinite t.left := MorphismProperty.of_isPullback sw ‹IsFinite r.left›
  have : Etale t.left := MorphismProperty.of_isPullback sw ‹Etale r.left›
  have : Surjective t.left := MorphismProperty.of_isPullback sw ‹Surjective r.left›
  have : LocallyOfFiniteType V.hom := by rw [← Over.w s]; infer_instance
  have : QuasiCompact V.hom := by rw [← Over.w s]; infer_instance
  have : IsSeparated V.hom := by rw [← Over.w s]; infer_instance
  have : LocallyOfFiniteType W.hom := by rw [← Over.w t]; infer_instance
  have : QuasiCompact W.hom := by rw [← Over.w t]; infer_instance
  have : IsReduced W.left :=
    Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_of_isReduced t.left
  let B := geometricBaseChange k (AlgebraicClosure k)
  obtain ⟨σ, hp, hs, smul, sg⟩ := restrictAction (pv.map B) ρ w mul gal
  obtain ⟨τ, hq, ht, tmul, tg⟩ := restrictAction (pw.map B) ρ w mul gal
  obtain ⟨a, b, comm, eqv⟩ := hL j i p q r s t hr sv sw
  exact invariantsLocalization (PadicAlgCl ℓ) Γ (D.H U) (D.H X) (D.H Z)
    (D.H V) (D.H Y) (D.H W) a b (T.map s) (T.map r) (T.map t)
    (action D σ smul) (action D ρ mul) (action D τ tmul) comm
    (fun g ↦ eqv (σ g) (ρ g) (τ g) (hp g) (hq g))
    (fun n g ↦ fixed T r (ρ g) (w g) n)
    (hU s Γ σ hs smul sg) (hZ t Γ τ ht tmul tg)

end CoverDescent

open CoverDescent

/-- Compact pullback identifies the base groups with the geometric invariants. -/
theorem coverDescent : CoverDescentStatement.{u} := by
  intro ℓ _ k _ _ _ _ D T hA hL Y X _ _ _ _
  let G : CommGroupScheme (Spec (.of k)) :=
    { toGrp := (CommGrp.trivial _).toGrp, comm := (CommGrp.trivial _).comm }
  have : Smooth G.X.hom := by change Smooth (𝟙 (Spec (.of k))); infer_instance
  have all := equivariantInduction k G (fun X _ _ _ ↦ DescentAt T X)
    (fun X _ _ _ _ ↦ separated T hA X) (by
      intro X U Z _ _ _ _ _ _ _ _ j i _ _ _ _ _ hr _ _ _ hU hZ
      exact step T hL X U Z j i hr hU hZ)
  exact all X (ModObj.trivialAction G.X X) (Y := Y)

end Langlands.Ngo.Counting
