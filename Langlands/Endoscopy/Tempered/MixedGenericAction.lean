import Langlands.Endoscopy.Tempered.MixedGenericActionStatement
import Langlands.Endoscopy.Tempered.MixedLeviAction
import Langlands.Endoscopy.Tempered.ResidualNaturalityProof
import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof
import Langlands.Endoscopy.Tempered.GenericCoefficientProof
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Generic action for a mixed Levi after connected restriction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Induction.BinaryTensor FiniteTensor Packet MixedLevi
open scoped Classical TensorProduct
universe u v w i g r o a h j l k s t

namespace MixedLevi

-- Slice maps in the two factors as in the naturality proof for signed lifts.
section
variable {G H V W X Y : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

private theorem naturalMapLeft (π : Representation ℂ G V) (τ : Representation ℂ G W)
    (A : Module.End ℂ V) (B : Module.End ℂ W)
    (hn : ∀ p : π.IntertwiningMap τ, p.toLinearMap ∘ₗ A = B ∘ₗ p.toLinearMap)
    (f : V ⊗[ℂ] X →ₗ[ℂ] W ⊗[ℂ] Y)
    (hf : ∀ g x y, f (π g x ⊗ₜ[ℂ] y) = TensorProduct.map (τ g) LinearMap.id (f (x ⊗ₜ[ℂ] y)))
    (x : V) (y : X) :
    f (A x ⊗ₜ[ℂ] y) = TensorProduct.map B LinearMap.id (f (x ⊗ₜ[ℂ] y)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_contractRight
  intro μ
  rw [map_sub, sub_eq_zero, contractRight_map]
  let p : π.IntertwiningMap τ :=
    { toLinearMap := contractRight μ ∘ₗ f ∘ₗ (TensorProduct.mk ℂ V X).flip y
      isIntertwining' := fun g => LinearMap.ext fun b => by
        change contractRight μ (f (π g b ⊗ₜ[ℂ] y)) = τ g (contractRight μ (f (b ⊗ₜ[ℂ] y)))
        rw [hf, contractRight_map] }
  exact LinearMap.congr_fun (hn p) x

private theorem swapMap (B : Module.End ℂ Y) (v : W ⊗[ℂ] Y) :
    (TensorProduct.comm ℂ W Y) (TensorProduct.map LinearMap.id B v) =
      TensorProduct.map B LinearMap.id ((TensorProduct.comm ℂ W Y) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul w y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem naturalProduct [TopologicalSpace G]
    (π : Representation ℂ G V) (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (ρ : Representation ℂ H X) (σ : Representation ℂ H Y) (N : Subgroup H)
    (A : Module.End ℂ V) (B : Module.End ℂ X) (C : Module.End ℂ Y)
    (hn : ∀ p : Representation.IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype),
      p.toLinearMap ∘ₗ B = C ∘ₗ p.toLinearMap)
    (f : V ⊗[ℂ] X →ₗ[ℂ] V ⊗[ℂ] Y)
    (hf : ∀ g ∈ (⊤ : Subgroup G).prod N, ∀ x,
      f (Induction.BinaryTensor.external π ρ g x) = Induction.BinaryTensor.external π σ g (f x)) :
    f ∘ₗ TensorProduct.map A B = TensorProduct.map A C ∘ₗ f := by
  have hπ (p : π.IntertwiningMap π) : p.toLinearMap ∘ₗ A = A ∘ₗ p.toLinearMap := by
    obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism π ha hi p
    rw [hz]
    exact LinearMap.ext fun x => (map_smul A z x).symm
  have hl := naturalMapLeft π π A A hπ f (fun g x y => by
    have e := hf (g, 1) ⟨Subgroup.mem_top _, N.one_mem⟩ (x ⊗ₜ[ℂ] y)
    change f (π g x ⊗ₜ[ℂ] ρ 1 y) = TensorProduct.map (π g) (σ 1) (f (x ⊗ₜ[ℂ] y)) at e
    rw [map_one, map_one, Module.End.one_apply] at e
    exact e)
  let F := (TensorProduct.comm ℂ V Y).toLinearMap ∘ₗ f ∘ₗ (TensorProduct.comm ℂ X V).toLinearMap
  have hr := naturalMapLeft (ρ.comp N.subtype) (σ.comp N.subtype) B C hn F (fun h y x => by
    have e := hf (1, h.val) ⟨Subgroup.mem_top _, h.property⟩ (x ⊗ₜ[ℂ] y)
    change f (π 1 x ⊗ₜ[ℂ] ρ h.val y) = TensorProduct.map (π 1) (σ h.val) (f (x ⊗ₜ[ℂ] y)) at e
    rw [map_one, Module.End.one_apply] at e
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    rw [show (ρ.comp N.subtype) h = ρ h.val from rfl, e]
    exact swapMap (σ h.val) _)
  apply TensorProduct.ext'
  intro x y
  have he : f (x ⊗ₜ[ℂ] B y) = TensorProduct.map LinearMap.id C (f (x ⊗ₜ[ℂ] y)) := by
    apply (TensorProduct.comm ℂ V Y).injective
    rw [swapMap]
    simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] using hr y x
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hl, he]
  exact LinearMap.congr_fun (show TensorProduct.map A LinearMap.id ∘ₗ TensorProduct.map LinearMap.id C =
      TensorProduct.map A C from TensorProduct.ext' fun v w => rfl) _

private lemma family [TopologicalSpace G] (π : Representation ℂ G V) (ha : IsAdmissible π)
    (hi : π.IsIrreducible) {I : Type*} {Z : I → Type*} [∀ b, AddCommGroup (Z b)]
    [∀ b, Module ℂ (Z b)] (ρ : ∀ b, Representation ℂ H (Z b)) (N : Subgroup H)
    (U : Module.End ℂ V) (b : I → ℂ) (D : ∀ j, Module.End ℂ (Z j))
    (hn : ∀ j k (p : Representation.IntertwiningMap ((ρ j).comp N.subtype) ((ρ k).comp N.subtype)),
      p.toLinearMap ∘ₗ (b j • D j) = (b k • D k) ∘ₗ p.toLinearMap)
    {δ : (G × H) ≃* (G × H)} (A : ∀ b, Extension δ (external π (ρ b)))
    (hh : ∀ j, (A j).toLinearMap = b j • TensorProduct.map U (D j)) :
    NaturalOn ((⊤ : Subgroup G).prod N) (fun b => external π (ρ b)) A := by
  let C := fun j => b j • D j
  have ht (j) : (A j).toLinearMap = TensorProduct.map U (C j) :=
    (hh j).trans (TensorProduct.map_smul_right (b j) U (D j)).symm
  intro j k f hf
  rw [ht, ht]
  exact naturalProduct π ha hi (ρ j) (ρ k) N U (C j) (C k) (hn j k) f hf

private def forward (π : Representation ℂ G V) (θ : G ≃* G)
    (A : Representation.Equiv (π.comp θ.symm.toMonoidHom) π) : Extension θ π :=
  Representation.Equiv.mk A.toLinearEquiv fun m => by
    have h := A.isIntertwining' (θ m)
    change A.toLinearMap.comp (π (θ.symm (θ m))) = (π (θ m)).comp A.toLinearMap at h
    rw [θ.symm_apply_apply] at h
    exact h

end

/-- A Whittaker functional on a retract of a pullback is fixed by an operator `E`
compatible with an operator `A` on the ambient representation, provided `A` fixes
every functional for the pushed-forward character. -/
private theorem fixRetract {M L X Y : Type*} [Group M] [Group L]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ι : L →* M) (U : Subgroup L) (χ : U →* ℂˣ)
    (e : U ≃* U.map ι) (he : ∀ n, (e n).val = ι n.val)
    (τ : Representation ℂ M X) (π : Representation ℂ L Y)
    (A : Module.End ℂ X) (E : Module.End ℂ Y)
    (hf : ∀ Ω : functionals (U.map ι) (χ.comp e.symm.toMonoidHom) τ, Ω.val.comp A = Ω.val)
    (f : π.IntertwiningMap (τ.comp ι)) (q : Representation.IntertwiningMap (τ.comp ι) π)
    (hq : ∀ x, q (f x) = x) (hE : ∀ x, f (E x) = A (f x))
    (ω : functionals U χ π) : ω.val.comp E = ω.val := by
  have hv : ω.val.comp q.toLinearMap ∈ functionals (U.map ι) (χ.comp e.symm.toMonoidHom) τ := by
    intro m x
    obtain ⟨n, rfl⟩ := e.surjective m
    change ω.val (q (τ (e n).val x)) = (χ (e.symm (e n)) : ℂ) * ω.val (q x)
    rw [he, e.symm_apply_apply, ← ω.property n]
    exact congrArg ω.val (Representation.IntertwiningMap.isIntertwining _ _ q n.val x)
  apply LinearMap.ext
  intro x
  have hh := LinearMap.congr_fun (hf ⟨_, hv⟩) (f x)
  change ω.val (q (A (f x))) = ω.val (q (f x)) at hh
  rw [← hE, hq, hq] at hh
  exact hh

private theorem finish {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
    [MeasurableSpace P.M] [BorelSpace P.M] {J : Type j} [Fintype J] {V : J → Type l}
    [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)] (π : ∀ c, Representation ℂ P.M (V c))
    (E : ∀ c, (d.act (π c)).Equiv (π c)) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ)
    (hlev : ∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) :
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (R₀ : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (R₀ c) Ω Ωd) →
        let R := fun c => P.ind (π c)
        let Z := fun c => d.selfMap (π c) (R₀ c) (E c)
        FixesGeneric Z Δ Y χ ∧
        ∀ (μG : Measure G) [μG.IsHaarMeasure] (hR : ∀ c, IsAdmissible (R c)) (c₀ : J),
          Nontrivial (functionals Y χ (R c₀)) →
          (∀ c, c ≠ c₀ → ¬ Nontrivial (functionals Y χ (R c))) →
          ∃ z : Occ Δ → ℂ, Diagonal Z Δ z ∧
            (∀ f, operatorSum μG R hR Z f = ∑ b, z b * theta μG Δ b f) ∧
            (∃ b : Occ Δ, b.1 = c₀ ∧ Generic Δ Y χ b ∧
              (∀ b', Generic Δ Y χ b' → b' = b) ∧ z b = 1) ∧
            (∑ b, if Generic Δ Y χ b then z b else 0) = 1 := by
  intro Y χ C R₀ Δ hP hdom hemb hker hgen R Z
  have hf : FixesGeneric Z Δ Y χ := by
    apply selfMapFixesGeneric.{h,l,j,s,t} P d π R₀ E Δ Y χ
    · exact fun c hc' => (hgen c hc').1
    · intro c hc'
      obtain ⟨_, hrank, hsm, ω, Ω, Ωd, hω, hΩ, hJ, hJd, hW⟩ := hgen c hc'
      refine ⟨Ω, Ωd, hΩ, hW, ?_⟩
      exact jacquetValue_comp_map C χ P (E c) hJ hJd hrank hP hdom hemb hker hsm (hlev c ω)
        (fun h0 => hω (Subtype.ext h0))
  refine ⟨hf, fun μG _ hR c₀ hg hu => ?_⟩
  obtain ⟨z,hz,htr,ho,hs,_⟩ := genericCoefficient μG Y χ R hR Z Δ c₀ (hgen c₀ hg).1 hu hf
  exact ⟨z,hz,htr,ho,hs⟩

private theorem descend {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    (H : Subgroup M) (hH : IsOpen (H : Set M)) [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
    [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
    (α : P.M ≃ₜ* H) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (δ : M ≃* M)
    (hμ : ν.map α = μ.comap ((↑) : H → M)) (hw : ∀ m, δ (α m).val = (α (d.levi m)).val)
    {I : Type o} {Y : I → Type r} [∀ b, AddCommGroup (Y b)] [∀ b, Module ℂ (Y b)]
    (τ : ∀ b, Representation ℂ M (Y b)) (hadm : ∀ b, IsAdmissible (τ b))
    (A : ∀ b, Representation.Equiv ((τ b).comp δ.symm.toMonoidHom) (τ b))
    (nat : NaturalOn H τ (fun b => forward (τ b) δ (A b)))
    (ι : P.M →* M) (hι : ι = H.subtype.comp α.toMonoidHom)
    (e : U₀ ≃* U₀.map ι) (he : ∀ m : U₀, (e m).val = ι m.val)
    (hforms : ∀ b, ∀ Ω : functionals (U₀.map ι) (χ₀.comp e.symm.toMonoidHom) (τ b),
      Ω.val.comp (A b).toLinearMap = Ω.val) :
    let σ := fun b => ((τ b).comp H.subtype).comp α.toMonoidHom
    ∀ (S : ∀ b, Splitting.{h,r,r,k} (σ b)) {J : Type j} [Fintype J] {V : J → Type l}
      [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ P.M (V c)) (hπ : ∀ c, IsAdmissible (π c))
      (tag : ∀ b, (S b).I → J),
    (∀ c, ∃ b i, tag b i = c) → (∀ b i, Nonempty (((S b).rep i).Equiv (π (tag b i)))) →
    ∃ E : ∀ c, (d.act (π c)).Equiv (π c),
      (∀ c b (f : (π c).IntertwiningMap (σ b)) y, f (E c y) = A b (f y)) ∧
      (∀ b f, twistedDistribution μ (τ b) (hadm b) (A b).toLinearMap
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
        ∑ i : (S b).I, twistedDistribution ν (π (tag b i)) (hπ (tag b i))
          (E (tag b i)).toLinearMap f) ∧
      (∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) ∧
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (R₀ : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (R₀ c) Ω Ωd) →
        let R := fun c => P.ind (π c)
        let Z := fun c => d.selfMap (π c) (R₀ c) (E c)
        FixesGeneric Z Δ Y χ ∧
        ∀ (μG : Measure G) [μG.IsHaarMeasure] (hR : ∀ c, IsAdmissible (R c)) (c₀ : J),
          Nontrivial (functionals Y χ (R c₀)) →
          (∀ c, c ≠ c₀ → ¬ Nontrivial (functionals Y χ (R c))) →
          ∃ z : Occ Δ → ℂ, Diagonal Z Δ z ∧
            (∀ f, operatorSum μG R hR Z f = ∑ b, z b * theta μG Δ b f) ∧
            (∃ b : Occ Δ, b.1 = c₀ ∧ Generic Δ Y χ b ∧
              (∀ b', Generic Δ Y χ b' → b' = b) ∧ z b = 1) ∧
            (∑ b, if Generic Δ Y χ b then z b else 0) = 1 := by
  subst ι
  intro σ S J _ V _ _ π hπ tag htag heq
  obtain ⟨E, hem, htr⟩ := leviOccurrenceDescent μ H hH ν α δ d.levi hμ hw τ hadm
    (fun b => forward (τ b) δ (A b)) nat S π hπ tag htag heq
  have hlev (c) (ω : functionals U₀ χ₀ (π c)) : ω.val.comp (E c).toLinearMap = ω.val := by
    obtain ⟨b, i, rfl⟩ := htag c
    obtain ⟨a⟩ := heq b i
    let f := ((S b).inc i).comp a.symm.toIntertwiningMap
    let q := a.toIntertwiningMap.comp ((S b).proj i)
    apply fixRetract (H.subtype.comp α.toMonoidHom) U₀ χ₀ e he (τ b) (π (tag b i)) (A b).toLinearMap (E (tag b i)).toLinearMap
      (hforms b) f q _ (hem _ _ f) ω
    intro y
    change a ((S b).proj i ((S b).inc i (a.symm y))) = y
    rw [(S b).retract, a.apply_symm_apply]
  exact ⟨E, hem, htr, hlev, finish P d π E U₀ χ₀ hlev⟩

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    (p : B.ProperInduction x) (L : B.GeneralLinear)

private theorem glSimple : (p.glModel L).IsIrreducible := by
  let : ∀ j, (L.factor (p.gl j)).representation.IsIrreducible :=
    fun j => (L.rep (p.gl j)).val.exists_eq.choose_spec.1
  exact FiniteTensor.isIrreducible_external (fun j => (L.factor (p.gl j)).representation)
    (fun j φ => (admissibleSchur_scalarEndomorphism _ (L.rep (p.gl j)).property
      (L.rep (p.gl j)).val.exists_eq.choose_spec.1 φ).exists)

private theorem packetFamily (y : Key K) (s : A (B.P y).I) (ε : (B.group y).X)
    (hn : ResidualNatural B y s ε)
    {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (ha : IsAdmissible π) (hi : π.IsIrreducible)
    (U : Module.End ℂ V) (δ : (G × (B.group y).X) ≃* (G × (B.group y).X)) :
    let ρ := fun b => ((B.group y).model ((B.packet y).toSupport b).val).representation
    let τ := fun b => external π (ρ b)
    ∀ T : ∀ b, Representation.Equiv ((τ b).comp δ.symm.toMonoidHom) (τ b),
      (∀ b, (T b).toLinearMap = B.sign y b s • TensorProduct.map U (ρ b ε)) →
      NaturalOn ((⊤ : Subgroup G).prod (residualGroup B y)) τ
        (fun b => forward (τ b) δ (T b)) := by
  intro ρ τ T hh
  exact family π ha hi ρ (residualGroup B y) U (fun b => B.sign y b s) (fun b => ρ b ε)
    hn (δ := δ) (fun b => forward (τ b) δ (T b)) hh

end MixedLevi

set_option maxHeartbeats 3600000 in
/-- Descent from the identified operators and invariance on the two axes.
This form applies also to connected groups with arbitrary component labels. -/
theorem mixedGenericActionFromOperators :
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      ResidualNatural B y s ε →
      (∀ b, let c := Q.toSupport b
        (T c).extension.toLinearMap = B.sign y b s • TensorProduct.map U.toLinearMap
          (((B.group y).model c.val).representation ε)) →
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ)
      (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    (∀ b (M : Subgroup (p.Levi L)) (χ : M →* ℂˣ),
      (∀ n : N, ∃ m : M, m.val = (n.val, 1) ∧ χ m = ψ n) →
      (∀ n : N₀, ∃ m : M, m.val = (1, n.val) ∧ χ m = ξ n) →
      ∀ Ω : functionals M χ (p.inducing L (Q.toSupport b)),
        Ω.val.comp (T (Q.toSupport b)).extension.toLinearMap = Ω.val) →
    let μ := (blocks p L).haar.prod (B.group y).haar
    let H := (⊤ : Subgroup (p.GLProduct L)).prod (residualGroup B y)
    let hH : IsOpen (H : Set (p.Levi L)) := isOpen_univ.prod (B.group y).identity.isOpen
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      (α : P.M ≃ₜ* H) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ),
    ν.map α = μ.comap ((↑) : H → p.Levi L) →
    (∀ m, w.act (α m).val = (α (d.levi m)).val) →
    (∀ n : N, ∃ m : U₀, (α m.val).val = (n.val, 1) ∧ χ₀ m = ψ n) →
    (∀ n : N₀, ∃ m : U₀, (α m.val).val = (1, n.val) ∧ χ₀ m = ξ n) →
    let τ := fun b => p.inducing L (Q.toSupport b)
    let σ := fun b => ((τ b).comp H.subtype).comp α.toMonoidHom
    let A := fun b => (T (Q.toSupport b)).extension.toLinearMap
    ∀ (S : ∀ b, Splitting.{h,max g r,max g r,k} (σ b)) {J : Type j} [Fintype J] {V : J → Type l}
      [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ P.M (V c)) (hπ : ∀ c, IsAdmissible (π c))
      (tag : ∀ b, (S b).I → J),
    (∀ c, ∃ b i, tag b i = c) → (∀ b i, Nonempty (((S b).rep i).Equiv (π (tag b i)))) →
    ∃ E : ∀ c, (d.act (π c)).Equiv (π c),
      (∀ c b (f : (π c).IntertwiningMap (σ b)) y, f (E c y) = A b (f y)) ∧
      (∀ b f, twistedDistribution μ (τ b) (p.inducing_admissible L (Q.toSupport b)) (A b)
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
        ∑ i : (S b).I, twistedDistribution ν (π (tag b i)) (hπ (tag b i))
          (E (tag b i)).toLinearMap f) ∧
      (∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) ∧
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (R₀ : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (R₀ c) Ω Ωd) →
        let R := fun c => P.ind (π c)
        let Z := fun c => d.selfMap (π c) (R₀ c) (E c)
        FixesGeneric Z Δ Y χ ∧
        ∀ (μG : Measure G) [μG.IsHaarMeasure] (hR : ∀ c, IsAdmissible (R c)) (c₀ : J),
          Nontrivial (functionals Y χ (R c₀)) →
          (∀ c, c ≠ c₀ → ¬ Nontrivial (functionals Y χ (R c))) →
          ∃ z : Occ Δ → ℂ, Diagonal Z Δ z ∧
            (∀ f, operatorSum μG R hR Z f = ∑ b, z b * theta μG Δ b f) ∧
            (∃ b : Occ Δ, b.1 = c₀ ∧ Generic Δ Y χ b ∧
              (∀ b', Generic Δ Y χ b' → b' = b) ∧ z b = 1) ∧
            (∑ b, if Generic Δ Y χ b then z b else 0) = 1 := by
  intro W _ _ K B x p L _ _ P₀ w T θ ε y Q U s rc hh N ψ N₀ ξ fix
    μ H hH G _ _ _ _ _ _ _ P d _ _ _ _ ν _ α U₀ χ₀ hμ hw hN hN₀ τ
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let A' := fun b => (T (Q.toSupport b)).extension
  -- Keep the tensor identity separate from the specialization to the full operator.
  have hn := packetFamily.{u,v,w,i,g,r,o,g,max g r} (B := B) y s ε rc (p.glModel L)
    (p.glModel_admissible L) (glSimple.{u,v,w,i,g,r,o} p L) U.toLinearMap w.act.toMulEquiv
  have hn' := hn A'
  have nat := hn' hh
  let ι := H.subtype.comp α.toMonoidHom
  let e := U₀.equivMapOfInjective ι (Subtype.val_injective.comp α.injective)
  let χ' := χ₀.comp e.symm.toMonoidHom
  have he (m : U₀) : (e m).val = ι m.val := rfl
  have hχ (m : U₀) : χ' (e m) = χ₀ m := congrArg χ₀ (e.symm_apply_apply m)
  have hforms (b) : ∀ Ω : functionals (U₀.map ι) χ' (τ b), Ω.val.comp (A' b).toLinearMap = Ω.val := by
    refine fix b _ _ ?_ ?_
    · intro n
      obtain ⟨m, hm, hm'⟩ := hN n
      exact ⟨e m, hm, (hχ m).trans hm'⟩
    · intro n
      obtain ⟨m, hm, hm'⟩ := hN₀ n
      exact ⟨e m, hm, (hχ m).trans hm'⟩
  have hd := descend.{g,max g r,o,h,j,l,k,s,t} μ H hH P d ν α U₀ χ₀ w.act.toMulEquiv hμ hw τ
    (fun b => p.inducing_admissible L (Q.toSupport b)) A'
  have nd := hd nat ι rfl e he
  exact nd hforms

set_option maxHeartbeats 3600000 in
/-- Naturality on the residual restrictions suffices for descent, including when
there is no outside component in the group of points. -/
theorem mixedGenericActionOfNatural :
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P₀ : ParabolicModel (B.group x).X (p.Levi L)) (w : P₀.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    let y := p.residual
    let Q := B.packet y
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      MixedLevi.Compatible T s ε → ResidualNatural B y s ε →
      (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      (∃ f, Φ f ≠ 0 ∧ ∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
          MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j)) →
    ∀ (N : Subgroup (p.GLProduct L)) (ψ : N →* ℂˣ)
      (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ),
    SignedResidualGeneric B y D s ε N₀ ξ →
    (∀ ℓ : functionals N ψ (p.glModel L), ℓ.val.comp U.toLinearMap = ℓ.val) →
    let μ := (blocks p L).haar.prod (B.group y).haar
    let H := (⊤ : Subgroup (p.GLProduct L)).prod (residualGroup B y)
    let hH : IsOpen (H : Set (p.Levi L)) := isOpen_univ.prod (B.group y).identity.isOpen
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      (α : P.M ≃ₜ* H) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ),
    ν.map α = μ.comap ((↑) : H → p.Levi L) →
    (∀ m, w.act (α m).val = (α (d.levi m)).val) →
    (∀ n : N, ∃ m : U₀, (α m.val).val = (n.val, 1) ∧ χ₀ m = ψ n) →
    (∀ n : N₀, ∃ m : U₀, (α m.val).val = (1, n.val) ∧ χ₀ m = ξ n) →
    let τ := fun b => p.inducing L (Q.toSupport b)
    let σ := fun b => ((τ b).comp H.subtype).comp α.toMonoidHom
    let A := fun b => (T (Q.toSupport b)).extension.toLinearMap
    ∀ (S : ∀ b, Splitting.{h,max g r,max g r,k} (σ b)) {J : Type j} [Fintype J] {V : J → Type l}
      [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ P.M (V c)) (hπ : ∀ c, IsAdmissible (π c))
      (tag : ∀ b, (S b).I → J),
    (∀ c, ∃ b i, tag b i = c) → (∀ b i, Nonempty (((S b).rep i).Equiv (π (tag b i)))) →
    ∃ E : ∀ c, (d.act (π c)).Equiv (π c),
      (∀ c b (f : (π c).IntertwiningMap (σ b)) y, f (E c y) = A b (f y)) ∧
      (∀ b f, twistedDistribution μ (τ b) (p.inducing_admissible L (Q.toSupport b)) (A b)
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
        ∑ i : (S b).I, twistedDistribution ν (π (tag b i)) (hπ (tag b i))
          (E (tag b i)).toLinearMap f) ∧
      (∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) ∧
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (R₀ : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (R₀ c) Ω Ωd) →
        let R := fun c => P.ind (π c)
        let Z := fun c => d.selfMap (π c) (R₀ c) (E c)
        FixesGeneric Z Δ Y χ ∧
        ∀ (μG : Measure G) [μG.IsHaarMeasure] (hR : ∀ c, IsAdmissible (R c)) (c₀ : J),
          Nontrivial (functionals Y χ (R c₀)) →
          (∀ c, c ≠ c₀ → ¬ Nontrivial (functionals Y χ (R c))) →
          ∃ z : Occ Δ → ℂ, Diagonal Z Δ z ∧
            (∀ f, operatorSum μG R hR Z f = ∑ b, z b * theta μG Δ b f) ∧
            (∃ b : Occ Δ, b.1 = c₀ ∧ Generic Δ Y χ b ∧
              (∀ b', Generic Δ Y χ b' → b' = b) ∧ z b = 1) ∧
            (∑ b, if Generic Δ Y χ b then z b else 0) = 1 := by
  intro W _ _ K B D x p L _ _ P₀ w T θ ε hl y Q U s temp ha ecr hc rc hp Φ htest N ψ N₀ ξ hg hgl
  have hs := ((mixedLeviAction.{u,v,w,i,g,r,o,a} D p L P₀ w T θ ε hl).2.2.2 U s temp ha ecr hc htest).2
  have hsign (b j : Q.Occ) (hj : Q.toSupport j = Q.toSupport b) : B.sign y j s = B.sign y b s := by
    unfold PacketTable.sign
    rw [show (B.packet y).pairing j = (B.packet y).pairing b from hp j b (congrArg Subtype.val hj)]
  have hh := fun (b : Q.Occ) => (hs b (hsign b)).1
  intro μ H hH G _ _ _ _ _ _ _ P d _ _ _ _ ν _ α U₀ χ₀
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  refine mixedGenericActionFromOperators.{u,v,w,i,g,r,o,h,j,l,k,s,t} p L P₀ w T θ ε U s rc hh
    N ψ N₀ ξ ?_ P d ν α U₀ χ₀
  intro b M χ hM hM₀
  refine (hs b (hsign b)).2.2 N₀ ξ hg M χ hM₀ ?_
  intro ℓ hℓ
  refine hgl ⟨ℓ, fun n v => ?_⟩
  obtain ⟨m,hm,hm'⟩ := hM n
  have h := hℓ m (congrArg Prod.snd hm) v
  rw [hm', hm] at h
  exact h

set_option maxHeartbeats 1400000 in
theorem mixedGenericAction : MixedGenericActionStatement.{u,v,w,i,g,r,o,a,h,j,l,k,s,t} := by
  intro W _ _ K B D x p L _ _ P₀ w T θ ε hl y Q U s temp ha ecr hc rc hp
  have hn := residualNaturality B y hp s ε rc
  exact mixedGenericActionOfNatural.{u,v,w,i,g,r,o,a,h,j,l,k,s,t} D p L P₀ w T θ ε hl U s
    temp ha ecr hc hn hp

end Langlands.Endoscopy.Tempered
