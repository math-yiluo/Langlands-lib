import Langlands.Endoscopy.Tempered.MixedOrbitalStatement
import Langlands.Endoscopy.Tempered.MixedNormalization
import Langlands.Endoscopy.Tempered.MixedLeviAction
import Langlands.Endoscopy.Tempered.ResidualNaturalityProof
import Langlands.Endoscopy.CoTempered.OrderedResidualProof
import Langlands.Endoscopy.CoTempered.LeviIndexProof

/-! # The mixed Levi comparison in point-group coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable PacketTable.Transfers
open MeasureTheory HarmonicAnalysis BaseChange MixedLevi CoTempered Induction.BinaryTensor
open CoTempered.LeviIndex (ratio Supported pointTarget rowTarget pointTarget_ratio)
open scoped Classical TensorProduct
universe u v w i g r o a d

namespace MixedOrbital
private theorem move {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (A : Module.End ℂ V)
    (m l : G) (h : A ∘ₗ π m = π l ∘ₗ A) (f : SchwartzBruhat G) :
    twistedDistribution μ π hπ A (Hecke.TestFunction.leftTranslate m f) =
      twistedDistribution μ π hπ (π l ∘ₗ A) f := by
  let T := Character.finiteRankIntegratedAction μ π hπ f
  have e := FiniteRankEnd.trace_comp_of_hasNoetherianRange (T.val ∘ₗ A)
    (T.property.comp_right _) (π m)
  rw [twistedDistribution_apply, twistedDistribution_apply]
  refine Eq.trans ?_ (e.trans ?_)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun v => Hecke.integratedAction_leftTranslate μ π hπ.1 m f (A v)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    change T.val ∘ₗ (A ∘ₗ π m) = T.val ∘ₗ (π l ∘ₗ A)
    rw [h]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section Residual
variable {B : PacketTable.{u,v,w,i,g,r,o} K}

private theorem nz (B : PacketTable.{u,v,w,i,g,r,o} K) (G : B.C.G) :
    B.correction G ≠ 0 := by
  unfold PacketTable.correction
  split <;> norm_num

private theorem coeff (h : B.TrivialEndpoint) (G : B.C.G) :
    (↑(B.pointIndex G) : ℂ)⁻¹ = B.correction G * (↑(B.C.kind G).index : ℂ)⁻¹ := by
  rw [(localIndex.{u,v,w,i,g,r,o,0} h).1 G, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (nz B G), one_mul]


variable (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) (s : A (B.P y).I)
    (H : LocalGroup.{g}) (S : Distribution H.X)
private theorem supported_scale {k : SchwartzBruhat (H.X × LeviCycles.Pair D y s)}
    (h : Supported D y s H k) (c : ℂ) : Supported D y s H (c • k) := by
  intro z hz
  apply h z
  change c * k z ≠ 0 at hz
  exact right_ne_zero_of_mul hz

private theorem stable_value (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P) (f : B.S.ConnectedTest P.group) :
    Generic.tableStable B P L f.val = B.S.connectedValue P L f := by
  simp only [Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

set_option maxHeartbeats 1200000 in
private theorem test_sum (g : SchwartzBruhat H.X) {n : ℕ} (k : Fin n → (D.E y s).Tests) :
    Supported D y s H (SchwartzBruhat.tensor g (LeviCycles.sumTest D y s k)) ∧
    rowTarget D y s H S (SchwartzBruhat.tensor g (LeviCycles.sumTest D y s k)) =
      S g * ∑ j, (D.E y s).value (k j) := by
  constructor
  · rintro ⟨z,p,q⟩ hz
    change g z * LeviCycles.sumTest D y s k (p,q) ≠ 0 at hz
    have hn := right_ne_zero_of_mul hz
    unfold LeviCycles.sumTest at hn
    simp only [Submodule.coe_sum, Finset.sum_apply, SchwartzBruhat.tensor_apply] at hn
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨by_contra fun hp => hj (mul_eq_zero_of_left ((k j).1.property p hp) _),
      by_contra fun hq => hj (mul_eq_zero_of_right _ ((k j).2.property q hq))⟩
  · unfold rowTarget LeviCycles.sumTest
    rw [Distribution.tensor_apply_tensor, map_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Distribution.tensor_apply_tensor, stable_value, stable_value]
    rfl


section Endpoint
variable {x : Key K}

private theorem zero_element (hx : x.G = Index.splitEven 0) (s : A (B.P x).I) : s = 0 := by
  have hd := B.degree x
  rw [hx, ECR.Catalog.dimension] at hd
  change _ = 0 at hd
  rw [Multiset.sum_eq_zero_iff] at hd
  funext j
  have hj : (B.P x).block j ∈ (B.P x).blocks := by
    unfold ECR.Parameter.blocks ECR.Catalog.expand
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))))
  exact ((B.P x).family.pos j).ne' (hd _ (Multiset.mem_map_of_mem _ hj)) |>.elim

private theorem zero_det (hx : x.G = Index.splitEven 0) (s : A (B.P x).I) :
    (B.P x).family.det s = 0 := by rw [zero_element hx s, map_zero]

private theorem component (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0)
    (z : (B.group x).X) : B.S.component (B.P x).group z = 0 := by
  let : Subsingleton (B.group x).X := hB _ ((B.group_eq x).trans hx)
  rw [Subsingleton.elim z 1]
  exact ite_eq_left (show (1 : (B.group x).X) ∈ (B.group x).identity from one_mem _)

private def twist (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0) :
    B.S.DetTwist (B.P x).group where
  twist := Equiv.refl _
  involutive := fun _ => rfl
  trace := by
    intro π d f hf
    by_cases h : d = 0
    · simp [h]
    have hf0 : (f : SchwartzBruhat (B.group x).X) = 0 := by
      refine Subtype.ext (funext fun z => hf z ?_)
      rw [component hB hx]
      exact Ne.symm h
    change (B.group x).theta π f = _ * (B.group x).theta π f
    rw [hf0, map_zero, mul_zero]

private def action (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0) :
    (twist hB hx).PacketAction (B.packet x) where
  perm := Equiv.refl _
  label := fun _ => rfl
  weight := by
    intro j s
    rw [zero_det hx s, AddChar.map_zero_eq_one, one_mul]
    rfl


private theorem endpoint (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0)
    (s : A (B.P x).I) (ε : (B.group x).X) :
    ResidualNatural B x s ε ∧ ∀ N ξ, SignedResidualGeneric B x D s ε N ξ := by
  let : Subsingleton (B.group x).X := hB _ ((B.group_eq x).trans hx)
  rw [zero_element hx s, Subsingleton.elim ε 1]
  constructor
  · intro a b f
    simp [sign]
    rfl
  intro N ξ
  refine Or.inl ⟨rfl, zero_mem _, ?_⟩
  intro k _ z _
  rw [zero_element hx z]
  simp [sign]

end Endpoint
end Residual

variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    (L : B.GeneralLinear)

private theorem glSimple : (p.glModel L).IsIrreducible := by
  let : ∀ j, (L.factor (p.gl j)).representation.IsIrreducible :=
    fun j => (L.rep (p.gl j)).val.exists_eq.choose_spec.1
  exact FiniteTensor.isIrreducible_external (fun j => (L.factor (p.gl j)).representation)
    (fun j φ => (admissibleSchur_scalarEndomorphism _ (L.rep (p.gl j)).property
      (L.rep (p.gl j)).val.exists_eq.choose_spec.1 φ).exists)

variable {p L} {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X)
    (hl : ∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹))

set_option maxHeartbeats 1800000

private theorem endpointCompatible [SecondCountableTopology (B.group p.residual).X]
    (hB : B.TrivialEndpoint) (hx : p.residual.G = Index.splitEven 0)
    (s : A (B.P p.residual).I) : Compatible T s ε := by
  intro _
  have reg : (B.group p.residual).haar.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine ⟨(residualSpectrum B p.residual reg).2.1,
    (component hB hx ε).trans (zero_det hx s).symm, twist hB hx, action hB hx, fun j => ?_⟩
  dsimp only
  refine ⟨LinearEquiv.refl ℂ _, ?_, ?_⟩
  · intro y v
    rw [component hB hx y, AddChar.map_zero_eq_one, one_smul]
    rfl
  · intro v
    simp only [LinearEquiv.refl_toLinearMap]
    erw [TensorProduct.map_id]
    rfl

private theorem remove (U : Extension θ.toMulEquiv (p.glModel L))
    (c : p.Class) (b : ℂ) (he : (T c).extension.toLinearMap = b • TensorProduct.map U.toLinearMap
      (((B.group p.residual).model c.val).representation ε)) :
    original T ε c = b • TensorProduct.map U.toLinearMap LinearMap.id := by
  unfold original
  rw [he]
  refine LinearMap.ext fun v => ?_
  induction v using TensorProduct.inductionOn with
  | add v u hv hu => simp only [map_add, hv, hu]
  | tmul v u =>
    let ρ := ((B.group p.residual).model c.val).representation
    change (external (p.glModel L) ρ (1, ε⁻¹))
      ((b • TensorProduct.map U.toLinearMap (ρ ε)) (v ⊗ₜ[ℂ] u)) = _
    rw [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, external_tmul, map_one,
      Module.End.one_apply, ρ.inv_self_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
    rfl

variable [∀ j, SecondCountableTopology (L.points (p.gl j))]

private theorem detect (ho : ∃ n : ℕ, 0 < n ∧ ∀ m, (⇑θ)^[n] m = m)
    (U : Extension θ.toMulEquiv (p.glModel L)) (F : Set (SchwartzBruhat (p.GLProduct L)))
    (hs : Submodule.span ℂ F = ⊤) : ∃ f ∈ F,
      twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap f ≠ 0 := by
  obtain ⟨n,hn,hθ⟩ := ho
  have hi := twistedDistribution_linearIndependent_of_iterate (blocks p L).haar θ.toMulEquiv
    θ.continuous n hn hθ (fun _ : Unit => p.glModel L) (fun _ => p.glModel_admissible L)
    (fun _ => glSimple p L) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ => U.toLinearMap) (fun _ m => U.isIntertwining' m) (fun _ => U.injective)
  by_contra! h
  exact hi.ne_zero () (LinearMap.ext_on hs fun f hf => h f hf)

variable [SecondCountableTopology (B.group p.residual).X]

omit [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X] in
private theorem untranslate (f : SchwartzBruhat (p.GLProduct L))
    (h : SchwartzBruhat (B.group p.residual).X) :
    Hecke.TestFunction.leftTranslate ((1, ε⁻¹) : p.Levi L) (SchwartzBruhat.tensor f h) =
      SchwartzBruhat.tensor f (Hecke.TestFunction.leftTranslate ε⁻¹ h) := by
  ext z
  change f ((1 : p.GLProduct L)⁻¹ * z.1) * h ((ε⁻¹)⁻¹ * z.2) = f z.1 * h ((ε⁻¹)⁻¹ * z.2)
  simp

include hl in
set_option maxHeartbeats 3500000 in
private theorem trace (hB : B.TrivialEndpoint) (f : SchwartzBruhat (p.GLProduct L))
    (h : SchwartzBruhat (B.group p.residual).X) :
    pointTrace T ε (SchwartzBruhat.tensor f h) =
      B.correction (B.P p.residual).group * MixedLevi.trace T ε f h := by
  unfold pointTrace MixedLevi.trace
  rw [coeff hB, mul_assoc, ← untranslate (p := p) (L := L)]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  refine congrArg (_ * ·) ?_
  let c := (B.packet p.residual).toSupport j
  let m : p.Levi L := (1, ε⁻¹)
  have e : w.act.symm m = m := by
    apply w.act.injective
    rw [w.act.apply_symm_apply, hl m]
    simp [m]
  have ht := (T c).extension.isIntertwining' m
  change (T c).extension.toLinearMap.comp (p.inducing L c (w.act.symm m)) = _ at ht
  rw [e] at ht
  exact (move ((blocks p L).haar.prod (B.group p.residual).haar) (p.inducing L c)
    (p.inducing_admissible L c) (T c).extension.toLinearMap m m ht _).symm

end MixedOrbital
open MixedOrbital

set_option maxHeartbeats 8900000 in
theorem mixedOrbital : MixedOrbitalStatement.{u,v,w,i,g,r,o,a,d} := by
  intro image lifting W _ _ K B D hB x p L _ _ P w T θ ε hl ho y Q U s temp ha ecr rc hp
    Y geo Φ H S Γ O E F span transfers law
  have he := ecr y rfl p.smaller temp
  obtain ⟨hpe,hr⟩ := orderedResidual image lifting Y geo (he s)
  obtain ⟨f,hF,hf⟩ := detect (p := p) (L := L) θ ho U F span
  change Φ f ≠ 0 at hf
  obtain ⟨g,hΦ,hg⟩ := transfers f hF
  let src := fun (f₀ : SchwartzBruhat (p.GLProduct L)) h =>
    SchwartzBruhat.tensor f₀ (Hecke.TestFunction.leftTranslate ε⁻¹ h)
  let dst := fun (g₀ : SchwartzBruhat H.X) (n : ℕ) (k : Fin n → (D.E y s).Tests)
      (z : LeviProduct.Points D y s H) => g₀ z.1 * ∑ j, B.S.tensor (k j).1 (k j).2 z.2
  let shift := Hecke.TestFunction.leftTranslate ((1, ε⁻¹) : p.Levi L)
  let joint := fun (φ : SchwartzBruhat (p.Levi L)) (v : LeviProduct.Points D y s H → ℂ) =>
    ∃ t : SchwartzBruhat (H.X × LeviCycles.Pair D y s), ⇑t = v ∧
      ∀ γ δ, O γ (Distribution.partialApplySnd (OrderedResidual.source Y δ) (shift.symm φ)) =
        E γ (Distribution.partialApplySnd (OrderedResidual.target Y δ) t)
  have hs (f₀ h) : shift.symm (src f₀ h) = SchwartzBruhat.tensor f₀ h := by
    apply shift.symm_apply_eq.mpr
    exact (untranslate (p := p) (L := L) ε f₀ h).symm
  have hd (g₀ n k) : ⇑(SchwartzBruhat.tensor g₀ (LeviCycles.sumTest D y s k)) = dst g₀ n k := by
    funext z
    rw [SchwartzBruhat.tensor_apply]
    simp only [LeviCycles.sumTest, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have norm (f₀ h g₀ n k) (hj : joint (src f₀ h) (dst g₀ n k)) :
      MixedLevi.trace T ε f₀ h = S g₀ * ∑ j, (D.E y s).value (k j) := by
    obtain ⟨t,ht,hm⟩ := hj
    have eq : t = SchwartzBruhat.tensor g₀ (LeviCycles.sumTest D y s k) :=
      Subtype.ext (ht.trans (hd g₀ n k).symm)
    subst t
    obtain ⟨h₁,h₂⟩ := test_sum D y s H S g₀ k
    have e := law (SchwartzBruhat.tensor f₀ h) _ (supported_scale D y s H h₁ (ratio D y s))
      (fun γ δ => by
        rw [map_smul, map_smul, smul_eq_mul, ← hm γ δ, hs])
    have ht := MixedOrbital.trace (p := p) (L := L) (w := w) T θ ε hl hB f₀ h
    rw [ht, pointTarget_ratio D y s H S hB, h₂] at e
    exact mul_left_cancel₀ (nz B _) e
  have hm (h) (hh : B.S.Support (B.P y) s h) :
      ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation Q (D.E y s) n) ∧ joint (src f h) (dst g n k) := by
    obtain ⟨n,k,hk,rel,horb⟩ := hr.transfer h hh
    refine ⟨n,k,hk,rel,SchwartzBruhat.tensor g (LeviCycles.sumTest D y s k),hd g n k,?_⟩
    intro γ δ
    rw [hs, Distribution.partialApplySnd_tensor, Distribution.partialApplySnd_tensor, map_smul,
      map_smul, hg, horb]
    rfl
  have hz (heven : B.C.kind (B.P y).group = .evenO) (h)
      (hh : B.S.OnComponent ((B.P y).family.det s + 1) h) : joint (src f h) 0 := by
    refine ⟨0, rfl, fun γ δ => ?_⟩
    have e : OrderedResidual.source Y δ h = 0 := by
      rw [← map_zero (OrderedResidual.source Y δ)]
      apply hr.component heven
      intro v hv
      exact hh v (by rw [hv]; simp)
    rw [hs, Distribution.partialApplySnd_tensor, e, zero_smul, map_zero, map_zero, map_zero]
  have htest (h) (hh : B.S.Support (B.P y) s h) :
      ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
        (n ≠ 1 → ECR.Parabolic.TensorRelation Q (D.E y s) n) ∧
        MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j) := by
    obtain ⟨n,k,hk,rel,hj⟩ := hm h hh
    refine ⟨n,k,hk,rel,?_⟩
    rw [hΦ]
    exact norm f h g n k hj
  have hc : Compatible T s ε ∧ ResidualNatural B y s ε := by
    by_cases h0 : y.G = Index.splitEven 0
    · exact ⟨endpointCompatible (p := p) (L := L) (w := w) T ε hB h0 s,
        (endpoint D hB h0 s ε).1⟩
    have C := mixedNormalization.{u,v,w,i,g,r,o,a} D p L P w T θ ε hl U s temp ha ecr (rc h0) hp
    have h := C H S joint norm f g hΦ (hΦ.symm.trans_ne hf) hm (fun heven => Or.inl (hz heven))
    exact ⟨h.1,residualNaturality B y hp s ε (rc h0)⟩
  have hlevi := (mixedLeviAction.{u,v,w,i,g,r,o,a} D p L P w T θ ε hl).2.2.2
    U s temp ha ecr hc.1 ⟨f,hf,htest⟩
  refine ⟨hpe,hc.1,hc.2,⟨f,hF,hf,htest⟩,hlevi.1,?_,fun h0 => (endpoint D hB h0 s ε).2⟩
  intro j c
  have hs' (k) (hk : Q.toSupport k = c) : B.sign y k s = B.sign y j s := by
    unfold PacketTable.sign
    rw [hp k j (congrArg Subtype.val hk)]
  have eq := (hlevi.2 j hs').1
  exact ⟨eq,MixedOrbital.remove (p := p) (L := L) (w := w) T θ ε U c _ eq⟩

end Langlands.Endoscopy.Tempered
