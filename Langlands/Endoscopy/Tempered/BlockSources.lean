import Langlands.Endoscopy.Tempered.BlockSourcesStatement
import Langlands.Endoscopy.Tempered.SignedBlockLines
import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.WhittakerNormalizationProof
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.Jacquet.ProductFactorCompression
import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Smooth.Schur.Proof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Whittaker
open Langlands.GeneralLinear HarmonicAnalysis CuspidalSupport Induction.BinaryTensor Jacquet
open scoped TensorProduct
universe u v w i g r o a f k

namespace BlockSources

private theorem slice_action {G H : Type*} [Group G] [Group H] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (τ : Representation ℂ H W) (φ : Module.Dual ℂ W)
    (g : G) (v : V ⊗[ℂ] W) :
    firstSlice φ (external ρ τ (g, 1) v) = ρ g (firstSlice φ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b => simp [external_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 1000000 in
/-- Contract a single-axis intertwining relation on a finite tensor product
with a further residual factor. The map supplied on the whole space need
only be injective. -/
theorem axisEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ j, Group (G j)] {V : ι → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    {H : Type*} [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : ∀ j, Representation ℂ (G j) (V j)) (τ : Representation ℂ H W)
    (hρ : ∀ j, (ρ j).IsIrreducible) (hτ : τ.IsIrreducible) (j : ι) (θ : MulAut (G j))
    (E : Module.End ℂ ((⨂[ℂ] j, V j) ⊗[ℂ] W)) (hi : Function.Injective E)
    (he : ∀ g z, E (external (FiniteTensor.external ρ) τ (Pi.mulSingle j g, 1) z) =
      external (FiniteTensor.external ρ) τ (Pi.mulSingle j (θ g), 1) (E z)) :
    Nonempty ((ρ j).Equiv ((ρ j).comp θ.toMonoidHom)) := by
  let : ∀ i, Nontrivial (V i) := fun i => nontrivial_of_isIrreducible (ρ i)
  let := nontrivial_of_isIrreducible τ
  let := isIrreducible_comp_of_surjective (ρ j) θ.toMonoidHom θ.surjective
  obtain ⟨v, hv⟩ := exists_tprod_ne_zero (K := ℂ) (V := V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  -- Choose both contractions on the same image so their composite survives.
  have hn := (map_ne_zero_iff E hi).mpr (TensorMultiplicity.tmul_ne_zero hv hw)
  obtain ⟨φ, hφ⟩ := exists_firstSlice_ne_zero _ hn
  obtain ⟨c, hc, hcf⟩ := exists_factor_contraction j _ hφ
  let e : V j →ₗ[ℂ] (⨂[ℂ] i, V i) := (PiTensorProduct.tprod ℂ).toLinearMap v j
  have hin (g : G j) (x : V j) : e (ρ j g x) ⊗ₜ[ℂ] w =
      external (FiniteTensor.external ρ) τ (Pi.mulSingle j g, 1) (e x ⊗ₜ[ℂ] w) := by
    simp only [e, MultilinearMap.toLinearMap_apply, external_tmul, external_mulSingle_tprod,
      Function.update_self, Function.update_idem, map_one, Module.End.one_apply]
  have hout (g : G j) (z) : c (FiniteTensor.external ρ (Pi.mulSingle j g) z) = ρ j g (c z) := by
    have h : c ∘ₗ FiniteTensor.external ρ (Pi.mulSingle j g) = ρ j g ∘ₗ c := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro y
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, external_mulSingle_tprod]
      exact hcf (ρ j g) y
    exact LinearMap.congr_fun h z
  let T : (ρ j).IntertwiningMap ((ρ j).comp θ.toMonoidHom) :=
    { toLinearMap := c ∘ₗ firstSlice φ ∘ₗ E ∘ₗ (TensorProduct.mk ℂ _ W).flip w ∘ₗ e
      isIntertwining' := fun g => LinearMap.ext fun x => by
        change c (firstSlice φ (E (e (ρ j g x) ⊗ₜ[ℂ] w))) =
          ρ j (θ g) (c (firstSlice φ (E (e x ⊗ₜ[ℂ] w))))
        rw [hin, he, slice_action, hout] }
  have hT : T ≠ 0 := by
    intro h
    apply hc
    have hx : c (firstSlice φ (E (e (v j) ⊗ₜ[ℂ] w))) = 0 :=
      congrArg (fun A : (ρ j).IntertwiningMap ((ρ j).comp θ.toMonoidHom) => A (v j)) h
    simpa only [e, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using hx
  exact ⟨T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)⟩

section Single
variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {π : Representation ℂ G V} {θ : MulAut G} {N : Subgroup G} {χ : N →* ℂˣ}

private theorem pins (h : TemperedGLCoordinates.{g,r,f,k} n π θ N χ) :
    ∀ x : N, ∃ y : N, θ x = y.val ∧ χ y = χ x := by
  obtain ⟨l, hl, E, m, F, _, _, σ, hσ, e, _, _, _, he, ψ, d, hψ, hd, hc⟩ := h
  let := E.canonicalTopologicalData.topology
  intro x
  obtain ⟨u, rfl⟩ := d.surjective x
  refine ⟨d (upperTwist σ hσ (m + 1) u), ?_, ?_⟩
  · rw [hd, hd, he]
    rfl
  · rw [hc, hc, ← entrywiseCharacter_eq_standardCharacter]
    exact entrywiseCharacter_upperTwist σ hσ ψ.complex
      (fun x => congrArg Circle.coeHom (hψ x)) u

variable [TopologicalSpace G]

private theorem projection (ha : IsAdmissible π) (hi : π.IsIrreducible) :
    TwistedGL.IsStandardProjection (Representation.IntertwiningMap.id π) := by
  let := nontrivial_of_isIrreducible π
  refine ⟨?_, Function.surjective_id, Langlands.Classification.isIrreducibleHead_self π hi, ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact fun h => hx (congrArg (fun A : π.IntertwiningMap π => A x) h)
  · intro A
    obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism π ha hi A
    exact ⟨c, fun x => congrArg (fun A : π.IntertwiningMap π => A x) hc⟩

private theorem normalize (h : TemperedGLCoordinates.{g,r,f,k} n π θ N χ)
    (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (S : V ≃ₗ[ℂ] V) (hS : ∀ m v, S (π m v) = π (θ m) (S v)) :
    ∃ (Ω : functionals N χ π) (T : WhittakerTwist θ π Ω), Function.Involutive T.op ∧
      ∀ (ℓ : functionals N χ π) (U : WhittakerTwist θ π ℓ), U.op = T.op := by
  obtain ⟨hd, ht⟩ := h.line
  have hn : Nontrivial (functionals N χ π) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; exact Nat.one_pos)
  obtain ⟨Ω, hΩ⟩ := exists_ne (0 : functionals N χ π)
  have line (ℓ : functionals N χ π) : ∃ c : ℂ, ℓ = c • Ω := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Ω hΩ).mp hd ℓ
    exact ⟨c, hc.symm⟩
  refine ⟨Ω, whittakerNormalization θ ht π N χ (pins h) Ω hΩ line S hS ?_⟩
  intro A hA
  let t : π.IntertwiningMap π := ⟨A.toLinearMap, fun m => LinearMap.ext (hA m)⟩
  exact (projection ha hi).2.2.2 t

private theorem unique (h : TemperedGLCoordinates.{g,r,f,k} n π θ N χ)
    (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (S : V ≃ₗ[ℂ] V) (hS : ∀ m v, S (π m v) = π (θ m) (S v))
    (hf : ∀ ℓ : functionals N χ π, ℓ.val.comp S.toLinearMap = ℓ.val)
    (A : V ≃ₗ[ℂ] V) (hA : ∀ m v, A (π m v) = π (θ m) (A v))
    (hg : ∀ ℓ : functionals N χ π, ℓ.val.comp A.toLinearMap = ℓ.val) : A = S := by
  obtain ⟨Ω, T, _, hu⟩ := normalize h ha hi S hS
  let U : WhittakerTwist θ π Ω := ⟨S, T.nonzero, hS, LinearMap.congr_fun (hf Ω)⟩
  let Z : WhittakerTwist θ π Ω := ⟨A, T.nonzero, hA, LinearMap.congr_fun (hg Ω)⟩
  exact (hu Ω Z).trans (hu Ω U).symm

end Single

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (R : D.Operators) (p : B.Presentation x)
    (θ : ∀ b, MulAut (R.linear.points b))

set_option maxHeartbeats 1000000 in
private theorem reflected (c : p.Class)
    (hl : ∀ w m, (R.lift p w).act m =
      (fun j => SignedTensor.entry (fun b => ⇑(θ b)) (SignedTensor.source w.preserves j)
        (w.flip j) (m.1 (w.perm.symm j)), m.2)) (j : Fin p.t) :
    let b := p.gl j
    let π := (R.linear.factor b).representation
    Nonempty (π.Equiv (π.comp (θ b).toMonoidHom)) := by
  let w := (p.reflGen j).2
  have hact (g : R.linear.points (p.gl j)) :
      (R.lift p w).act (Pi.mulSingle j g, 1) = (Pi.mulSingle j (θ _ g), 1) := by
    rw [hl]
    congr 1
    funext k
    change flipBy (θ (p.gl k)) ((Pi.single j 1 : Fin p.t → ZMod 2) k)
      ((Pi.mulSingle j g : R.linear.tuples p) k) = _
    by_cases hk : k = j
    · subst k
      simp [flipBy]
    · simp [flipBy, Pi.single_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk]
  let E := R.extension p w 0 c
  apply axisEquiv (fun i => (R.linear.factor (p.gl i)).representation)
    ((B.group p.residual).model c.val).representation
    (fun i => (R.linear.rep (p.gl i)).val.exists_eq.choose_spec.1)
    c.val.val.exists_eq.choose_spec.1 j (θ _) E.toLinearMap (EquivLike.injective E)
  intro g z
  -- Evaluate at the forward image to cancel the inverse action in the source.
  have e := Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap
    ((R.lift p w).act (Pi.mulSingle j g, 1)) z
  change E (R.linear.inducing p c ((R.lift p w).act.symm
      ((R.lift p w).act (Pi.mulSingle j g, 1))) z) =
    R.linear.inducing p c ((R.lift p w).act (Pi.mulSingle j g, 1)) (E z) at e
  rw [ContinuousMulEquiv.symm_apply_apply, hact] at e
  exact e

private theorem source (L : B.GeneralLinear) (b : B.C.Block) (θ : MulAut (L.points b))
    (N : Subgroup (L.points b)) (χ : N →* ℂˣ)
    (h : TemperedGLCoordinates.{g,r,f,k} (B.C.dim b) (L.factor b).representation θ N χ)
    (e : (L.factor b).representation.Equiv ((L.factor b).representation.comp θ.toMonoidHom)) :
    ∃ s : L.StandardSource b θ, s.I.IsIrreducible ∧
      (⟨s.N, s.χ⟩ : Σ A : Subgroup (L.points b), A →* ℂˣ) = ⟨N, χ⟩ := by
  have hi := (L.rep b).val.exists_eq.choose_spec.1
  have ha := (L.rep b).property
  obtain ⟨Ω, T, hs, _⟩ := normalize h ha hi e.toLinearEquiv
    (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap)
  exact ⟨{ V := L.factor b
           I := (L.factor b).representation
           N := N
           χ := χ
           Ω := Ω
           twist := T
           square := hs
           q := Representation.IntertwiningMap.id _
           projection := projection ha hi }, hi, rfl⟩

end BlockSources

set_option maxHeartbeats 1600000 in
/-- The reflected extension gives the required equivalence before normalization.
Choose a source once per label and use descent on its identity quotient. -/
theorem blockSources : BlockSourcesStatement.{u,v,w,i,g,r,o,a,f,k} := by
  intro W _ _ K B D x R p ht hn θ N χ hl h
  obtain ⟨c⟩ := hn (p.proper ht).smaller
  have coord (j) := h j ((p.proper ht).gl_smaller j)
  have make (b) (hb : ∃ j, p.gl j = b) :
      ∃ s : R.linear.StandardSource b (θ b), s.I.IsIrreducible ∧
        (⟨s.N, s.χ⟩ : Σ A : Subgroup (R.linear.points b), A →* ℂˣ) = ⟨N b, χ b⟩ := by
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨e⟩ := BlockSources.reflected R p θ c hl j
    exact BlockSources.source R.linear _ _ _ _ (coord j) e
  -- The occurrence argument is a proposition, so repeated labels share a source.
  choose S hS using make
  obtain ⟨ex, hd, fixes, _⟩ := signedBlockLines.{u,v,w,i,g,r,o,f,k} p R.linear ht θ S N χ
    (fun j _ => ⟨(hS _ ⟨j, rfl⟩).1, (hS _ ⟨j, rfl⟩).2, coord j⟩)
  refine ⟨S, fun j => hS _ ⟨j, rfl⟩, ex, ?_⟩
  intro Y hY
  constructor
  · unfold Transfers.Operators.SignedLifts GeneralLinear.Twists.conjugate
    rw [hY.1]
    exact hl
  · intro j
    obtain ⟨_, hf⟩ := fixes Y hY j
    refine ⟨(coord j).line.2, hd j, hf, ?_⟩
    exact BlockSources.unique (coord j) (R.linear.rep _).property
      (R.linear.rep _).val.exists_eq.choose_spec.1 (Y.T _) (hY.2 _ ⟨j, rfl⟩).2.1 hf

end Langlands.Endoscopy.Tempered
