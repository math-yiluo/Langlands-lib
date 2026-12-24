import Langlands.Endoscopy.Weighted.LeviPreimage
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.CentralIsogeny.Uniqueness
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Descent.GaloisHom

/-! # Galois descent of the comparison of Levi preimages -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LeviPreimage
open GroupScheme

universe u
variable {k : Type u} [Field k]
  {G G' D D' H H' P P' R : GroupScheme (Spec (CommRingCat.of k))}
  {d : D ⟶ G} {d' : D' ⟶ G'} {π : H ⟶ D} {π' : H' ⟶ D'}
  {i : R ⟶ G} {i' : R ⟶ G'} {j : P ⟶ H} {j' : P' ⟶ H'} {f : P ⟶ R} {f' : P' ⟶ R}

/-- A map from a connected reductive source into the preimage is determined
by its composite into the Levi, even when the preimage has a central torus. -/
theorem cancel (A : LeviPreimage (π ≫ d) i j f) (c : IsSimplyConnectedDerivedCover d π)
    {X : GroupScheme (Spec (CommRingCat.of k))} (hX : IsConnectedReductive X)
    {a b : X ⟶ P} (h : a ≫ f = b ≫ f) : a = b := by
  apply A.represents.hom_ext
  apply c.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive hX
  apply c.isDerivedSubgroup.isRepresentedBy.hom_ext
  simp only [Category.assoc, A.commutes]
  rw [← Category.assoc a f, h, Category.assoc]

variable (K : Type u) [Field K] [Algebra k K]
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap k K)

/-- The two ambient groups may differ over the ground field. Over `K` an
isomorphism identifies the two embeddings of the same Levi. -/
def Aligned (i : R ⟶ G) (i' : R ⟶ G') : Prop :=
  ∃ e : (𝔹).obj G ≅ (𝔹).obj G', (𝔹).map i ≫ e.hom = (𝔹).map i'

variable {K}

theorem Aligned.restrict (h : Aligned K i i') {R₀ : GroupScheme (Spec (CommRingCat.of k))}
    (r : R₀ ⟶ R) : Aligned K (r ≫ i) (r ≫ i') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [Functor.map_comp, Functor.map_comp, Category.assoc, he]⟩

set_option maxHeartbeats 800000 in
/-- Descend the geometric comparison using uniqueness over the common
Levi. No descent datum on the ambient isomorphism is needed. -/
theorem compareGeometric [IsGalois k K] [IsAffineHom P'.X.hom]
    (A : LeviPreimage (π ≫ d) i j f) (B : LeviPreimage (π' ≫ d') i' j' f')
    (c : IsSimplyConnectedDerivedCover d π) (c' : IsSimplyConnectedDerivedCover d' π')
    (hP : IsConnectedReductive P) (h : Aligned K i i') :
    ∃! t : P ≅ P', t.hom ≫ f' = f := by
  obtain ⟨e, he⟩ := h
  let b := algebraBaseMap k K
  have : IsAffineHom P.X.hom := hP.isAffineHom
  have hPK : IsConnectedReductive ((𝔹).obj P) := connectedReductiveFieldExtensionStatement k K P hP
  have cK := c.fieldBaseChange K
  have cK' := c'.fieldBaseChange K
  obtain ⟨u, hu⟩ := lift cK cK' e
  have A₁ := A.baseChange b
  have B₁ := B.baseChange b
  dsimp only at A₁ B₁
  rw [Functor.map_comp] at A₁ B₁
  obtain ⟨t, ht⟩ := A₁.compareOver B₁ e u hu he
  have hg : ∀ σ : K ≃ₐ[k] K,
      (GroupScheme.baseChange (galoisBaseMap k K σ)).map t.hom ≫
        (descentBaseChangeIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) P').hom =
      (descentBaseChangeIso b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) P).hom ≫ t.hom := by
    intro σ
    let a := galoisBaseMap k K σ
    have ha : a ≫ b = b := galoisBaseMap_over k K σ
    apply B₁.cancel cK' (IsConnectedReductive.of_iso (descentBaseChangeIso b a ha P) hPK)
    rw [Category.assoc, Category.assoc, ht, ← descentBaseChangeIso_naturality b a ha f',
      ← Category.assoc, ← Functor.map_comp, ht, descentBaseChangeIso_naturality]
  let t₀ := Descent.GaloisHom.iso t.hom hg
  have ht₀ : t₀.hom ≫ f' = f := by
    let : Surjective b := (fieldExtension_fpqc k K).1
    let : Flat b := (fieldExtension_fpqc k K).2.1
    let : QuasiCompact b := (fieldExtension_fpqc k K).2.2
    have hb : (𝔹).map t₀.hom = t.hom := Descent.GaloisHom.baseChange_iso_hom _ hg
    apply Grp.hom_ext
    apply (Over.pullback b).map_injective
    change ((𝔹).map (t₀.hom ≫ f')).hom.hom = ((𝔹).map f).hom.hom
    rw [Functor.map_comp, hb, ht]
  exact ⟨t₀, ht₀, fun v hv => Iso.ext (B.cancel c' hP (hv.trans ht₀.symm))⟩

end Langlands.Endoscopy.Weighted.LeviPreimage
