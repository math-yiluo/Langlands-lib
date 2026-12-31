import Langlands.Endoscopy.TransferFactor.ArchSignProperties
import Langlands.Endoscopy.TransferFactor.ADataChangePairing
import Langlands.Endoscopy.TransferFactor.ADataChangeSplitting

/-! # Evaluation of the change of splitting invariant at infinity -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange.Family

open LocalDuality Rigid

universe u

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : Family ρ R T) (g : Gauge ρ R)
  (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))


open Arch
variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
  [IsSepClosure F K]

/-- The class of the signed cocycle for a non-norm pairs by evaluation at
any one signed basis vector. -/
private theorem value_signed (hT : IsTorus T.toGrp)
    (e : Gauge.signed R ≃+ Ylat F K T)
    (he : ∀ σ m, e (g.action σ m) = torusAction F K T σ (e m))
    (hy : ∀ x ∈ R, D.y x = e (g.vec x)) {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hs : IsSymmetric ρ a)
    (hn : ¬ IsRootNorm ρ a (D.b a)) (κ : fixedDual (torusAction F K T)) :
    HasSignValue F K T κ (D.changeClass g ho) (κ.val (ofAdd (e (g.vec a)))) := by
  have hsplit := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
    (E := K) T hT
  have hc : D.changeClass g ho ≠ 1 :=
    fun h => hn (g.norm_of_trivial hsplit e D hy he ho h ha hs)
  obtain ⟨d, hd, _⟩ := (signDuality F K T hT).1.2.2.1
  have hne : (d (D.changeClass g ho)).toAdd.val ≠ 0 := by
    intro h
    apply hc
    apply d.injective
    rw [map_one]
    exact congrArg ofAdd (Subtype.ext h)
  apply (hd κ _ _).mp
  change onCoinvariants (torusAction F K T) κ
    (ofAdd (d (D.changeClass g ho)).toAdd.val) = _
  rw [g.coinvariant e he ha htrans _ hne]
  rfl

/-- Push the signed cocycle forward along the map induced by the
cocharacters in the given family. -/
theorem arch_value_nonnorm (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) {a : X} (ha : a ∈ R)
    (htrans : ∀ x ∈ R, ∃ σ, ρ σ a = x) (hs : IsSymmetric ρ a)
    (hn : ¬ IsRootNorm ρ a (D.b a)) (κ : fixedDual (torusAction F K T)) :
    HasSignValue F K T κ (D.changeClass g ho) (κ.val (ofAdd (D.y a))) := by
  obtain ⟨S, f, e, hS, he, hf⟩ := g.realize hr ho hT D.neg D.galois
  let E : Family ρ R S :=
    { y := fun x => e (g.vec x)
      b := D.b
      neg := fun x hx => by rw [g.vec_neg hx, map_neg]
      even := D.even
      galois := fun σ x hx => by rw [← g.action_vec σ hx, he]
      equiv := D.equiv }
  obtain ⟨p, ⟨hp, _⟩, _⟩ := (signDuality F K S hS).2 T hT f
  obtain ⟨ξ, hη, _⟩ := hp κ
  have hval := E.value_signed g ho hS e he (fun _ _ => rfl) ha htrans hs hn ξ
  rw [hη, hf a ha] at hval
  obtain ⟨d, hd, _⟩ := (signDuality F K T hT).1.2.2.1
  apply (hd κ _ _).mp
  rw [← D.map_changeClass g ho E f hf rfl]
  exact (signDescent F K S T hS hT f ξ κ hη _ _ _ hval ((hd κ _ _).mp rfl)).symm

end Langlands.Endoscopy.TransferFactor.ADataChange.Family

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange

open LocalDuality TwistedConjugacy

universe u

open Arch
private theorem class_prod {Γ G I : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup G]
    [MulDistribMulAction Γ G] (s : Finset I) (z : I → Cocycle Γ G)
    (hz : ∀ i, IsLocallyConstant (z i).val) :
    ∃ (c : Cocycle Γ G) (hc : IsLocallyConstant c.val),
      lcClass c hc = ∏ i ∈ s, lcClass (z i) (hz i) ∧
      ∀ σ, c.val σ = ∏ i ∈ s, (z i).val σ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => 1, by simp⟩, IsLocallyConstant.const 1, ?_, fun σ => ?_⟩
    · rw [Finset.prod_empty]
      rfl
    · rw [Finset.prod_empty]
  | @insert i s hi ih =>
    obtain ⟨c, hc, h, he⟩ := ih
    refine ⟨mulCocycle (z i) c, (hz i).mul hc, ?_, fun σ => ?_⟩
    · rw [Finset.prod_insert hi, ← h]
      rfl
    · rw [Finset.prod_insert hi, ← he]
      rfl

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R RH : Finset X}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Q" => Quotient (orbitSetoid ρ)

/-- Each symmetric orbit has its own index. All asymmetric roots are
grouped together in the fiber over `none`. -/
private def index (ρ : Representation ℤ (K ≃ₐ[F] K) X) (x : X) :
    Option (Quotient (orbitSetoid ρ)) :=
  if IsSymmetric ρ x then some (Quotient.mk (orbitSetoid ρ) x) else none

private theorem index_galois (σ : K ≃ₐ[F] K) (x : X) :
    index ρ (ρ σ x) = index ρ x := by
  have h : Quotient.mk (orbitSetoid ρ) (ρ σ x) = Quotient.mk (orbitSetoid ρ) x :=
    Quotient.sound ⟨σ, rfl⟩
  simp only [index, isSymmetric_galois_iff, h]

private theorem index_neg (x : X) : index ρ (-x) = index ρ x := by
  simp only [index, isSymmetric_neg_iff]
  split
  · exact congrArg some (Quotient.sound (by assumption))
  · rfl

variable (g : Gauge ρ R) (D : Family ρ R T)
  (ho : IsOpen (ρ.asGroupHom.ker : Set (K ≃ₐ[F] K)))

private def piece (j : Option Q) : Gauge ρ (R.filter (fun x => index ρ x = j)) where
  roots :=
    { galois_mem := fun σ x hx => by
        obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨g.roots.galois_mem σ x h, (index_galois σ x).trans he⟩
      neg_mem := fun x hx => by
        obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨g.roots.neg_mem x h, (index_neg x).trans he⟩
      zero_not_mem := fun h => g.roots.zero_not_mem (Finset.mem_filter.mp h).1 }
  pos := g.pos
  flip := fun x hx => g.flip x (Finset.mem_filter.mp hx).1

private def subfamily (j : Option Q) : Family ρ (R.filter (fun x => index ρ x = j)) T where
  y := D.y
  b := D.b
  neg := fun x hx => D.neg x (Finset.mem_filter.mp hx).1
  even := fun x hx => D.even x (Finset.mem_filter.mp hx).1
  galois := fun σ x hx => D.galois σ x (Finset.mem_filter.mp hx).1
  equiv := fun σ x hx => D.equiv σ x (Finset.mem_filter.mp hx).1

private def symOrbits (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X) :=
  (orbits ρ R).filter fun O => IsSymmetric ρ O.out

private theorem changeClass_prod :
    D.changeClass g ho = ∏ O ∈ symOrbits ρ R,
      (subfamily D (some O)).changeClass (piece g (some O)) ho := by
  let s : Finset (Option Q) := insert none ((symOrbits ρ R).image some)
  have hm (x : X) (hx : x ∈ R.filter g.pos) : index ρ x ∈ s := by
    unfold index
    split
    · rename_i h
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨Quotient.mk (orbitSetoid ρ) x,
        Finset.mem_filter.mpr ⟨mem_orbits.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, ?_⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_galois_eq_out (ρ := ρ) x
      rw [← hσ]
      exact h.galois σ
    · exact Finset.mem_insert_self ..
  obtain ⟨z, hz, hclass, hzval⟩ := class_prod s
    (fun j => (subfamily D j).z (piece g j)) (fun j => (subfamily D j).lc (piece g j) ho)
  have he : z = D.z g := by
    apply Subtype.ext
    funext σ
    rw [hzval]
    refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to hm
      (fun x => if g.pos (ρ σ⁻¹ x) then 1 else D.point x))
    refine Finset.prod_congr rfl fun j _ => ?_
    change ∏ x ∈ (R.filter (fun x => index ρ x = j)).filter g.pos,
      (if g.pos (ρ σ⁻¹ x) then 1 else D.point x) = _
    rw [Finset.filter_comm]
  subst z
  have hn : (subfamily D none).changeClass (piece g none) ho = 1 := by
    apply Family.class_eq_one_asymmetric
    intro x hx hs
    have h := (Finset.mem_filter.mp hx).2
    simp [index, hs] at h
  change D.changeClass g ho = ∏ j ∈ s, (subfamily D j).changeClass (piece g j) ho at hclass
  rw [hclass, show s = insert none ((symOrbits ρ R).image some) from rfl,
    Finset.prod_insert (by simp), hn, one_mul, Finset.prod_image (by
      intro i _ j _ h
      exact Option.some.inj h)]

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
  [IsSepClosure F K]

private theorem value_piece (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T))
    (hk : ∀ x ∈ R, κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH)
    {χ : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    (O : Q) (hO : O ∈ symOrbits ρ R) :
    HasSignValue F K T κ ((subfamily D (some O)).changeClass (piece g (some O)) ho)
      (if O.out ∉ RH then χ O.out (D.b O.out) else 1) := by
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hO
  have ha := out_mem_of_galois_stable g.roots.galois_mem hm
  have ha' : O.out ∈ R.filter (fun x => index ρ x = some O) :=
    Finset.mem_filter.mpr ⟨ha, by simp [index, hs, Quotient.out_eq]⟩
  have ht : ∀ x ∈ R.filter (fun x => index ρ x = some O), ∃ σ, ρ σ O.out = x := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    unfold index at h
    split at h
    · exact Quotient.exact ((Option.some.inj h).trans O.out_eq.symm)
    · contradiction
  have hb : D.b O.out ∈ pmRootFieldUnits ρ O.out := by
    intro σ hσ
    have he := (D.equiv σ _ ha).symm
    rcases hσ with h | h
    · rw [h] at he
      exact congrArg Units.val he
    · rw [h, D.even _ ha] at he
      exact congrArg Units.val he
  rw [hχ.quadratic _ ha hs _ hb]
  let E := subfamily D (some O)
  let p := piece g (some O)
  by_cases hn : IsRootNorm ρ O.out (D.b O.out)
  · rw [ite_eq_left hn, ite_self, E.class_eq_one_of_norm p ho ha' ht hn]
    obtain ⟨d, hd, _⟩ := (signDuality F K T hT).1.2.2.1
    exact (hd κ _ _).mp (by rw [map_one, map_one])
  · rw [ite_eq_right hn]
    have h := E.arch_value_nonnorm p ho hr hT ha' ht hs hn κ
    change HasSignValue _ _ _ _ _ (κ.val (ofAdd (D.y O.out))) at h
    split
    · rename_i hnot
      rw [D.kappa_eq_neg_one ha hs κ (mt (hk _ ha).mp hnot)] at h
      exact h
    · rename_i hh
      rw [(hk _ ha).mpr (not_not.mp hh)] at h
      exact h

/-- A change of scalar arguments by the ratio of two sets of `a`-data
pairs with a fixed dual point by the product over symmetric orbits outside
the roots on which that point is trivial. -/
theorem arch_pairing (hr : TorusGaloisCocharacterRealizationStatement.{u})
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T))
    (hk : ∀ x ∈ R, κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH)
    {χ : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    {a a' : X → Kˣ} (hb : ∀ x, D.b x = a' x / a x) :
    HasSignValue F K T κ (D.changeClass g ho) (aDataChangeFactor ρ R RH χ a a') := by
  have he : symOrbits ρ (R \ RH) = (symOrbits ρ R).filter (fun O => O.out ∉ RH) := by
    have hstab (σ : K ≃ₐ[F] K) (x : X) (hx : x ∈ R \ RH) : ρ σ x ∈ R \ RH := by
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨g.roots.galois_mem σ _ hm, fun h => hn ((hk x hm).mp ?_)⟩
      have h' := (hk _ (g.roots.galois_mem σ _ hm)).mpr h
      rwa [D.galois σ x hm, κ.property] at h'
    ext O
    simp only [symOrbits, Finset.mem_filter]
    constructor
    · rintro ⟨h, hs⟩
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp (out_mem_of_galois_stable hstab h)
      exact ⟨⟨mem_orbits.mpr ⟨O.out, hm, O.out_eq⟩, hs⟩, hn⟩
    · rintro ⟨⟨h, hs⟩, hn⟩
      exact ⟨mem_orbits.mpr ⟨O.out, Finset.mem_sdiff.mpr
        ⟨out_mem_of_galois_stable g.roots.galois_mem h, hn⟩, O.out_eq⟩, hs⟩
  obtain ⟨d, hd, _⟩ := (signDuality F K T hT).1.2.2.2
  apply (hd κ _ _).mp
  change _ = ∏ O ∈ symOrbits ρ (R \ RH), χ O.out (a' O.out / a O.out)
  rw [he, Finset.prod_filter, changeClass_prod, map_prod]
  refine Finset.prod_congr rfl fun O hO => ?_
  rw [← hb]
  exact (hd κ _ _).mpr (value_piece g D ho hr hT κ hk hχ O hO)

end Langlands.Endoscopy.TransferFactor.ADataChange

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange

open LocalDuality AlgebraicFundamentalGroup Rigid TwistedConjugacy

set_option backward.isDefEq.respectTransparency false

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {a : Choice F G} [IsAffineHom a.cover.X.hom]
  {d : GaloisPinningData F K a.cover}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}
  {sT : Multiplicative (a.lattice K) →* ℂˣ} {RH : Finset (splitCharacters F K a.torus)}
  (m : Transport a d e sT RH)

local notation "R" => rootFinset K a.inclusion
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus
local notation "ρsc" => characterLattice.galoisRepresentation F K a.scTorus

variable [hDual : Fact Arch.TorusDualityStatement.{u}]
include hDual

open Arch

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable [LocallyOfFiniteType a.cover.X.hom] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))

set_option maxHeartbeats 800000 in
theorem arch_value (hsc : ScRootPullbackStatement.{u}) (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (hgal : IsGaloisRootPairing ρ (torusAction F K a.torus) P)
    (hs : ∀ i : I, sT (ofAdd (P.coroot i)) = 1 ↔ P.root i ∈ RH)
    {χ : splitCharacters F K a.torus → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    {A A' : splitCharacters F K a.torus → Kˣ} {v v' : ℂˣ}
    (hv : Arch.IsDeltaIValue F K a d A sT v) (hv' : Arch.IsDeltaIValue F K a d A' sT v') :
    Arch.IsDeltaIValue F K a d A' sT (v * aDataChangeFactor ρ R RH χ A A') := by
  obtain ⟨hd, ha, B, _, κ, hB, ⟨z, hz, ⟨t, e, he, hw⟩, rfl⟩, hκ, hv⟩ := hv
  obtain ⟨_, ha', B', _, _, hB', _⟩ := hv'
  obtain ⟨m⟩ := exists_transport a d e P hsc conjugatingIsoRoots hG hP hgal hs he
  let D := m.family ha ha'
  have ho := open_kernel (K := K) a
  refine ⟨hd, ha', B', lcClass z hz * D.changeClass m.gauge ho, κ, hB', ?_, hκ, ?_⟩
  · refine ⟨mulCocycle z (D.z m.gauge), hz.mul (D.lc m.gauge ho), ⟨t, e, he, ?_⟩, rfl⟩
    intro σ
    obtain ⟨w, n, u, hn, hu, heq⟩ := hw σ
    refine ⟨w, n, u, hn, hu, ?_⟩
    change affinePointsTarget _ a.scInclusion _ (z.val σ * (D.z m.gauge).val σ) = _
    rw [mul_comm (z.val σ), map_mul, heq, m.part_change ha ha' hB hB', map_mul]
    simp only [D, mul_assoc]
  · have hdet (x) (hx : x ∈ R) : κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH := by
      rw [hκ]
      exact m.detect x hx
    have hp := arch_pairing m.gauge D ho torusGaloisCocharacterRealization a.scPreimage_isTorus
      κ hdet hχ (a := A) (a' := A') (fun _ => rfl)
    obtain ⟨p, hp', _⟩ := (signDuality F K a.scTorus a.scPreimage_isTorus).1.2.2.2
    apply (hp' κ _ _).mp
    rw [map_mul, (hp' κ _ _).mpr hv, (hp' κ _ _).mpr hp]

end Langlands.Endoscopy.TransferFactor.ADataChange
