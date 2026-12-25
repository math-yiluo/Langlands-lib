import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement
import Langlands.Endoscopy.Tempered.LeviGenericMemberProof
import Langlands.Endoscopy.Classification.SignedActionApplicationProof
import Langlands.Endoscopy.Classification.ProperInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open Langlands.GeneralLinear Whittaker HarmonicAnalysis

universe u v w i g r o f k

section Single
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {π : Representation ℂ G V} {θ : MulAut G} {N : Subgroup G} {χ : N →* ℂˣ}

private theorem inCoordinates {M : Type f} [Group M] (e : M ≃* G)
    (A : Subgroup M) (α : A →* ℂˣ) (d : A ≃* N)
    (hd : ∀ a, (d a).val = e a.val) (hc : ∀ a, χ (d a) = α a) :
    functionals N χ π = functionals A α (π.comp e.toMonoidHom) := by
  ext ℓ
  constructor
  · intro h a y
    have eq := h (d a) y
    rw [hd, hc] at eq
    exact eq
  · intro h a y
    obtain ⟨b, rfl⟩ := d.surjective a
    rw [hd, hc]
    exact h b y

set_option maxHeartbeats 800000 in
/-- Transport tempered genericity and the order of the pinned twist
from the matrix coordinates of a single factor. -/
theorem TemperedGLCoordinates.line (h : TemperedGLCoordinates.{g,r,f,k} n π θ N χ) :
    Module.finrank ℂ (functionals N χ π) = 1 ∧ Function.Involutive θ := by
  obtain ⟨l, hl, E, m, F, _, _, σ, hσ, e, _, hi, ht, he, ψ, d, _, hd, hc⟩ := h
  let := E.canonicalTopologicalData.topology
  constructor
  · obtain ⟨a⟩ := (RankinSelberg.analyticTemperedWhittakerType E ψ
      (π.comp e.toMonoidHom) hi ht).2.2
    rw [inCoordinates e _ _ d hd hc]
    exact a.finrank_eq.trans (Module.finrank_self ℂ)
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [he, he, glTwist_glTwist]

private theorem quotientFix {W : Type r} [AddCommGroup W] [Module ℂ W]
    {I : Representation ℂ G W} (hi : I.IsIrreducible) (q : I.IntertwiningMap π)
    (hq : TwistedGL.IsStandardProjection q) {Ω : functionals N χ I}
    (T : WhittakerTwist θ I Ω) (Y : V ≃ₗ[ℂ] V) (hY : TwistedGL.IsArthurDescent π T Y)
    (hd : Module.finrank ℂ (functionals N χ π) = 1) :
    ∀ ℓ : functionals N χ π, ℓ.val.comp Y.toLinearMap = ℓ.val := by
  let e := Representation.IntertwiningMap.ofBijective q
    ⟨(Representation.IsIrreducible.injective_or_eq_zero q).resolve_right hq.1, hq.2.1⟩
  let ω : functionals N χ π := ⟨Ω.val.comp e.symm.toLinearEquiv.toLinearMap, by
    intro u y
    change Ω.val (e.symm (π u.val y)) = _
    have he : e.symm (π u.val y) = I u.val (e.symm y) :=
      Representation.IntertwiningMap.isIntertwining π I e.symm.toIntertwiningMap u.val y
    rw [he]
    exact Ω.property u (e.symm y)⟩
  have hω (x) : ω.val (q x) = Ω.val x := by
    change Ω.val (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hn : ω ≠ 0 := by
    intro h
    apply T.nonzero
    apply Subtype.ext
    ext x
    rw [← hω, h]
    rfl
  intro ℓ
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' ω hn).mp hd ℓ
  ext y
  obtain ⟨x, rfl⟩ := hq.2.1 y
  change c • ω.val (Y (q x)) = c • ω.val (q x)
  rw [hY.2.2 q, hω, hω, T.normalized]

private theorem quotientFixDatum {W : Type r} [AddCommGroup W] [Module ℂ W]
    {I : Representation ℂ G W} (hi : I.IsIrreducible) (q : I.IntertwiningMap π)
    (hq : TwistedGL.IsStandardProjection q) {Ω : functionals N χ I}
    (T : WhittakerTwist θ I Ω) (Y : V ≃ₗ[ℂ] V) (hY : TwistedGL.IsArthurDescent π T Y)
    (D : Σ A : Subgroup G, A →* ℂˣ) (hD : ⟨N, χ⟩ = D)
    (hd : Module.finrank ℂ (functionals D.1 D.2 π) = 1) :
    ∀ ℓ : functionals D.1 D.2 π, ℓ.val.comp Y.toLinearMap = ℓ.val := by
  subst D
  exact quotientFix hi q hq T Y hY hd

end Single

private theorem productLine {J : Type i} [Fintype J] [DecidableEq J] (j : J)
    {G : J → Type g} [∀ a, Group (G a)] {V : J → Type r}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (ρ : ∀ a, Representation ℂ (G a) (V a)) (N : ∀ a, Subgroup (G a)) (ψ : ∀ a, N a →* ℂˣ)
    (h : ∀ a, Module.finrank ℂ (functionals (N a) (ψ a) (ρ a)) = 1)
    (A : Subgroup (∀ a, G a)) (α : A →* ℂˣ)
    (ha : ∀ a (n : N a), ∃ x : A, x.val = Pi.mulSingle a n.val ∧ α x = ψ a n)
    (hc : ∀ x : A, ∀ a, x.val a ∈ N a) :
    Module.finrank ℂ (functionals A α (FiniteTensor.external ρ)) = 1 := by
  choose u hu hα using ha
  let axis (a : J) : N a →* A :=
    { toFun := u a
      map_one' := Subtype.ext ((hu a 1).trans (Pi.mulSingle_one a))
      map_mul' := fun x y => Subtype.ext (by
        change (u a (x * y)).val = (u a x).val * (u a y).val
        rw [hu, hu, hu, Subgroup.coe_mul, Pi.mulSingle_mul]) }
  obtain ⟨e⟩ := (leviGenericMember.{0,0,r,max i g,g,i,0,max i r,g,r,0,0}.2 j
    (MulEquiv.refl (∀ a, G a)) A α N ψ axis hu hα hc
    (fun _ : Unit => FiniteTensor.external ρ) (fun _ => ρ)
    (fun _ => ⟨Representation.Equiv.refl _⟩) (fun _ a _ => h a)
    (MulEquiv.refl (G j)) (N j) (ψ j) (MonoidHom.id _) (fun _ => rfl) (fun _ => rfl)
    (fun a => a.property) (fun _ => ρ j) (fun _ => ⟨Representation.Equiv.refl _⟩)).1 ()
  exact e.finrank_eq.trans (h j)

set_option maxHeartbeats 1500000 in
/-- Use the degree bound before applying the block hypotheses, with one
standard projection for each label regardless of its multiplicity. -/
theorem signedBlockLines : SignedBlockLinesStatement.{u,v,w,i,g,r,o,f,k} := by
  intro W _ _ K B x p L ht θ S N ψ h line
  have hs (j) := h j ((p.proper ht).gl_smaller j)
  have hd (j) : Module.finrank ℂ (line (p.gl j)) = 1 := (hs j).2.2.line.1
  refine ⟨L.exists_twists p θ S, hd, ?_, ?_⟩
  · intro Y hY j
    refine ⟨?_, ?_⟩
    · rw [hY.1]
      exact (hs j).2.2.line.2
    let s := S (p.gl j) ⟨j, rfl⟩
    exact quotientFixDatum (hs j).1 s.q s.projection s.twist (Y.T _) (hY.2 _ ⟨j, rfl⟩)
      ⟨N (p.gl j), ψ _⟩ (hs j).2.1 (hd j)
  · exact productLine (J := Fin p.t) ⟨0, ht⟩ (fun j => (L.factor (p.gl j)).representation)
      (fun j => N (p.gl j)) (fun j => ψ (p.gl j)) hd

end Langlands.Endoscopy.Tempered
