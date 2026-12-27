import Langlands.Endoscopy.Tempered.SignedPlaceActionStatement
import Langlands.Endoscopy.Tempered.SignedTableAction
import Langlands.Endoscopy.Tempered.SignedOuterDataProof
import Langlands.Endoscopy.Tempered.SignedLeviWhittakerProof
import Langlands.Endoscopy.CoTempered.LeviEndpointProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker CoTempered
open scoped Classical

universe u v w i g r o a j t q f k

namespace TablePlace.SignedSource
section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

private theorem zeroComponent (h : x.G = Index.splitEven 0) (s : Packet.A (B.P x).I) :
    s = 0 := by
  have hd := B.degree x
  rw [h, ECR.Catalog.dimension] at hd
  change _ = 0 at hd
  rw [Multiset.sum_eq_zero_iff] at hd
  funext n
  have hn : (B.P x).block n ∈ (B.P x).blocks := by
    unfold ECR.Parameter.blocks ECR.Catalog.expand
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (Finset.mem_univ n)))))
  exact ((B.P x).family.pos n).ne' (hd _ (Multiset.mem_map_of_mem _ hn)) |>.elim

set_option maxHeartbeats 1600000 in
private theorem endpointProduct (F : R.LeviFactors p) (U : R.linear.Twists p)
    (hl : R.SignedLifts p U) (hB : B.TrivialEndpoint) (hx : p.residual.G = Index.splitEven 0)
    (w : p.Weyl) (s : Packet.A (B.P p.residual).I) (M : LeviProduct.Matching F w s 1 U) :
    F.ProductIdentity U w s := by
  have hc := ((leviEndpoint.{u,v,w,i,g,r,o,a,0,0} F U hB hx).2.2 w s).2.2.1
  choose z hz using fun c => (Transfers.Operators.leviSigned R p U hl c
    (R.inducing_admissible p c) (R.inducing_simple p c)).2.1 w
      ((B.P p.residual).family.centralRelations.mkQ s)
  refine ⟨1, Or.inl rfl, hc, fun h hh => ?_⟩
  obtain ⟨n, l, hm, hr, hj⟩ := M.product h hh
  refine ⟨n, l, hm, hr, fun f => ?_⟩
  have eq : F.trace w s 1 M.f h = M.stable M.g * ∑ j, (D.E p.residual s).value (l j) :=
    M.normalization _ M.g n l hj
  rw [LeviProduct.factor F hz, M.comparison] at eq
  rw [LeviProduct.factor F hz, mul_left_cancel₀ M.nonzero eq]

private theorem evenResidual (p : B.Presentation x) (h : B.C.kind (B.P x).group = .evenO) :
    B.C.kind (B.P p.residual).group = .evenO := by
  rw [B.kind, B.group_eq] at h ⊢
  have eq : ∀ G H : Index (Quadratic W), G.SameFamily H → H.kind = G.kind := by
    intro G H hs
    cases G <;> cases H <;> simp [Index.SameFamily, Index.kind] at hs ⊢
  exact (eq _ _ p.same).trans h

end

variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

include S in
private theorem residualTempered : P.p.residual.G.Tempered P.p.residual.ψ := by
  have hd := S.presents.2.mp S.tempered
  rw [P.p.blocks] at hd
  exact S.paired.1.2.mpr fun b hb =>
    hd b (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))

private theorem productIdentity : S.F.ProductIdentity S.Y P.z.toWeyl P.z.s₀ := by
  rcases S.residual with ⟨hc, _⟩ | ⟨hB, hx, he⟩
  · have ecr := S.lower _ rfl (P.p.proper S.proper).smaller S.residualTempered
    exact leviProduct P.R P.p S.F S.Y S.lifts ecr
      (fun _ _ h => congrArg (P.B.packet P.p.residual).pairing (S.free h))
      P.z.toWeyl P.z.s₀ S.ε hc S.matching
  · have M := S.matching
    rw [he] at M
    exact endpointProduct S.F S.Y S.lifts hB hx _ _ M

set_option maxHeartbeats 1800000 in
private theorem residualGeneric (ho : P.B.C.kind (P.B.P P.p.residual).group = .evenO) :
    SignedResidualGeneric P.B P.p.residual P.D P.z.s₀ S.ε S.N₀ S.ξ := by
  rcases S.residual with ⟨hc, ⟨h, sel⟩, det⟩ | ⟨_, hx, he⟩
  · obtain ⟨_, _, _, _, _, hg, _⟩ := signedResidualPacket P.B P.D P.x (P.p.proper S.proper)
      S.presents S.tempered S.paired S.free S.lower P.z.s₀ S.ε hc S.N₀ S.ξ h sel det
    exact hg (.inl ho)
  · refine .inl ⟨he, ?_, fun b _ z _ => ?_⟩
    · rw [zeroComponent hx P.z.s₀]
      exact zero_mem _
    · rw [zeroComponent hx z, PacketTable.sign, map_zero, AddChar.map_zero_eq_one]

theorem shift_sq : S.ε ^ 2 = 1 := by
  rcases S.residual with ⟨hc, _, _⟩ | ⟨_, _, he⟩
  · rcases hc with ⟨_,h⟩ | ⟨_,_,_,_,_,e,_,_,h₂,hr⟩
    · rw [h, one_pow]
    rw [hr]
    split
    · rw [one_pow]
    · exact h₂
  · rw [he, one_pow]

variable [hg : NonarchimedeanGroup (P.B.group P.x).X]

include hg in
set_option maxHeartbeats 6500000 in
/-- All inducing functionals are fixed, before using any comparison on
the induced space. -/
theorem shiftedFix (c : P.p.Class) (ω : functionals (S.A.prod S.N₀) (character S.α S.ξ)
    (P.R.linear.inducing P.p c)) :
    ω.val.comp (P.R.shifted P.p P.z.toWeyl P.z.s₀ S.ε c) = ω.val := by
  let A := S.A.prod S.N₀
  let χ := character S.α S.ξ
  have axis (j) (n : S.N (P.p.gl j)) :
      ∃ a : A, a.val = (Pi.mulSingle j n.val, 1) ∧ χ a = S.ψ _ n := by
    obtain ⟨a, ea, ha⟩ := S.axis j n
    refine ⟨(S.A.prodEquiv S.N₀).symm (a, 1), Prod.ext ea rfl, ?_⟩
    change S.α a * S.ξ 1 = _
    rw [map_one, mul_one, ha]
  have last (n : S.N₀) : ∃ a : A, a.val = (1, n.val) ∧ χ a = S.ξ n := by
    refine ⟨(S.A.prodEquiv S.N₀).symm (1, n), rfl, ?_⟩
    change S.α 1 * S.ξ n = _
    rw [map_one, one_mul]
  rcases S.residual with ⟨hc, ⟨h₀, sel⟩, det⟩ | ⟨_, hx, he⟩
  · have act := signedTableAction.{u,v,w,i,g,r,o,a,j,t,q,f,k,0,0,0}
      P.R P.p P.z S.proper S.presents S.tempered S.paired S.free S.lower S.ε hc
      S.N₀ S.ξ h₀ sel det S.θ S.sources S.N S.ψ S.coords S.Y S.F S.descends S.lifts
      S.productIdentity A χ axis last
    exact act.2.2.2.1 c ω
  have ho : P.B.C.kind (P.B.P P.p.residual).group = .evenO := by
    rw [P.B.kind, P.B.group_eq, hx]
    rfl
  obtain ⟨_, line, fix, _⟩ := signedBlockLines P.p P.R.linear S.proper S.θ S.sources S.N S.ψ S.coords
  have ha := PacketTable.sArthur_eq_zero S.paired.1 S.residualTempered
  obtain ⟨b, hb⟩ := c.property
  have hc : c = (P.B.packet P.p.residual).toSupport b := Subtype.ext hb.symm
  subst c
  have fixed := signedLeviWhittaker P.R P.p S.Y S.F S.proper S.residualTempered ha
    S.lower S.lifts (fun j => (fix S.Y S.descends j).1) P.z S.ε S.productIdentity
    S.N S.ψ S.N₀ S.ξ (S.residualGeneric ho) (fun j _ => line j)
    (fun j _ => (fix S.Y S.descends j).2) A χ axis last b
    (fun _ e => congrArg (P.B.packet P.p.residual).pairing (S.free (congrArg Subtype.val e)))
  exact fixed.2.2.2 ω

set_option maxHeartbeats 6500000 in
private theorem ordinary (N : Subgroup (P.B.group P.x).X) (η : N →* ℂˣ) (h : S.Ordinary N η) :
    ∀ (c : P.p.Class) (ℓ : functionals N η (P.R.ind P.p c)) y,
      ℓ.val (P.R.selfMap P.p P.z c y) = ℓ.val y := by
  intro c ℓ y
  by_cases hn : Nontrivial (functionals N η (P.R.ind P.p c))
  case neg =>
    have := not_nontrivial_iff_subsingleton.mp hn
    rw [Subsingleton.elim ℓ 0]
    rfl
  obtain ⟨Z, u, ω, hω, hu, hJ⟩ := h c hn
  obtain ⟨E, hE, hS⟩ := shiftedRealization P.R P.p P.z S.ε S.shift_sq c Z u hu
  exact ordinaryModel Z.model (P.R.linear.inducing P.p c) (P.R.selfMap P.p P.z c) u
    (u.normalizedOperator _ (Z.family _) (Z.scalar P.z.toWeyl)) hJ E hω
    (by rw [hE]
        exact S.shiftedFix c ω) hS ℓ y

set_option maxHeartbeats 2300000 in
private theorem exterior [NonarchimedeanGroup P.H] (h : S.Exterior) : P.OuterData := by
  obtain ⟨ho, out, split, δ, U, χ, hδ, hsq, hu, hp, det, unique, hr, branch, eqn⟩ := h
  obtain ⟨_, line, fix, dim⟩ := signedBlockLines P.p P.R.linear S.proper S.θ S.sources S.N S.ψ S.coords
  have ha := PacketTable.sArthur_eq_zero S.paired.1 S.residualTempered
  exact signedOuterData P δ U χ ho out split hδ hsq hu hp det unique S.A S.α S.N₀ S.ξ
    (dim S.A S.α S.axis S.projects) hr branch S.Y S.F S.proper S.residualTempered ha S.lower S.lifts
    (fun j => (fix S.Y S.descends j).1) S.ε S.productIdentity
    (fun _ _ e => congrArg (P.B.packet P.p.residual).pairing (S.free e)) S.N S.ψ
    (S.residualGeneric (evenResidual P.p ho)) (fun j _ => line j)
    (fun j _ => (fix S.Y S.descends j).2) S.axis eqn

end TablePlace.SignedSource

theorem signedPlaceAction : SignedPlaceActionStatement.{u,v,w,i,g,r,o,a,j,t,q,f,k} := by
  intro P _ S
  refine ⟨S.ordinary, ?_⟩
  intro _
  exact S.exterior

end Langlands.Endoscopy.Tempered
