import Langlands.Stabilization.Ordinary.LiftCells

/-! # Joint archimedean slices of the height extension -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.TraceFormula.Ordinary.RationalTest Set Filter Topology
open GeometricTests LocalTestData
open scoped CategoryTheory.MonObj Classical ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Ordinary.RealizedTests.Lift

attribute [local instance] Component.pointTopology component_group partTopology domainTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {V : Finset (Place F)}
  {Z : GlobalCentralTorus G} {ζ : Z.Character}
  (ha : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) (j : G.Indices V)

abbrev Arch := ∀ w : NumberField.InfinitePlace F, Factor j ⟨Sum.inl w,ha w⟩

def arch (x : G.ComponentPoints V j) : Arch ha j := fun w => x ⟨Sum.inl w,ha w⟩

/-- Replace the archimedean part as a single block. -/
def fill (x : G.ComponentPoints V j) (a : Arch ha j) : G.ComponentPoints V j
  | ⟨Sum.inl w,_⟩ => a w
  | ⟨Sum.inr p,h⟩ => x ⟨Sum.inr p,h⟩

def insertArch : Arch ha j →* G.ComponentPoints V j where
  toFun := fill ha j 1
  map_one' := by funext v; rcases v with ⟨w|p,h⟩ <;> rfl
  map_mul' := by
    intro a b
    funext v
    rcases v with ⟨w|p,h⟩
    · rfl
    · exact (one_mul _).symm

theorem continuous_insertArch : Continuous (insertArch ha j) := by
  apply continuous_pi
  rintro ⟨w|p,h⟩
  · exact continuous_apply w
  · exact continuous_const

theorem fill_eq (x : G.ComponentPoints V j) (a : Arch ha j) :
    fill ha j x a = insertArch ha j a * fill ha j x 1 := by
  funext v
  rcases v with ⟨w|p,h⟩
  · exact (mul_one _).symm
  · exact (one_mul _).symm

abbrev label (Lv : TransferLevels G) (ζ : Z.Character) : (Lv.tests ζ).infinite.Label :=
  fun w => j ⟨Sum.inl w,ha w⟩

variable {j} {Lv : TransferLevels G} {K : ArchCompact Z V}

/-- Maximality inside the height domain identifies the prescribed compact with
the whole product level. -/
theorem level_mem (S : Split (Z.domain V j)) (ζ : Z.Character)
    (hK : LocalLabels.ArchCompatible ha Lv K) (a : ↥((Lv.tests ζ).infinite.level (label ha j Lv ζ))) :
    ∃ k : K.group j, k.val.val = insertArch ha j a.val := by
  let U : Subgroup (Arch ha j) := (Lv.tests ζ).infinite.level (label ha j Lv ζ)
  have hc : IsCompact (U : Set (Arch ha j)) :=
    isCompact_univ_pi fun w : NumberField.InfinitePlace F =>
      Lv.compact (.inl w) (j ⟨.inl w,ha w⟩)
  let u := (insertArch ha j).comp U.subtype
  have hu : Continuous u := (continuous_insertArch ha j).comp continuous_subtype_val
  let := isCompact_iff_compactSpace.mp hc
  have hle : u.range ≤ Z.domain V j := S.compact_le _ (isCompact_range hu)
  let r : U →* Z.domain V j := u.codRestrict _ (fun x => hle ⟨x,rfl⟩)
  have hr : Continuous r := continuous_induced_rng.mpr hu
  have hi : AtInfinity r.range := by
    rintro ⟨_,b,rfl⟩ p hp
    rfl
  have hk : K.group j ≤ r.range := by
    intro k hk
    let y : K.group j := ⟨k,hk⟩
    refine ⟨⟨arch ha j k.val,fun w _ => hK j y w⟩,Subtype.ext ?_⟩
    funext v
    rcases v with ⟨w|p,h⟩
    · rfl
    · exact (K.infinity j y p h).symm
  have sub := K.maximal j r.range hi (isCompact_range hr) hk
  exact ⟨⟨r a,sub ⟨a,rfl⟩⟩,rfl⟩

variable {f : Z.Domain V → ℂ} {S : Split (Z.domain V j)} (b : S.Cut)

private theorem finite_slice (ζ : Z.Character) (hK : LocalLabels.ArchCompatible ha Lv K)
    (hf : K.FiniteType f) (x : G.ComponentPoints V j) :
    (fun a => b.extend (fun y => f ⟨j,y⟩) (fill ha j x a)) ∈
      biFinite ((Lv.tests ζ).infinite.level (label ha j Lv ζ)) := by
  obtain ⟨W,hW,hw⟩ := (K.finiteType_iff f).mp hf j
  let L := LinearMap.pi fun a : Arch ha j => (LinearMap.proj (R := ℂ) (fill ha j x a)).comp b.extend
  refine ⟨W.map L,(Submodule.fg_iff_finiteDimensional _).mp (hW.map L),?_⟩
  intro a c
  obtain ⟨k,hk⟩ := level_mem ha S ζ hK a
  obtain ⟨l,hl⟩ := level_mem ha S ζ hK c
  refine ⟨_,hw (k,l),?_⟩
  funext t
  change b.extend (fun y => f ⟨j,k.val * y * l.val⟩) (fill ha j x t) = _
  rw [← b.translate (fun y => f ⟨j,y⟩),hk,hl]
  apply congrArg (b.extend (fun y => f ⟨j,y⟩))
  funext v
  rcases v with ⟨w|p,h⟩
  · rfl
  · change 1 * x ⟨Sum.inr p,h⟩ * 1 = x ⟨Sum.inr p,h⟩
    rw [one_mul,mul_one]

private theorem smooth_slice (Lv : TransferLevels G) (ζ : Z.Character)
    (hf : SmoothOnDomain Z V f) (x : G.ComponentPoints V j) :
    (fun a => b.extend (fun y => f ⟨j,y⟩) (fill ha j x a)) ∈
      (Lv.tests ζ).infinite.smooth (label ha j Lv ζ) := by
  intro E _ _ M _ _ p hp
  have hp' : Regular E p := regular_joint (Lv.tests ζ).infinite _ hp
  let q := fun t => fill ha j x (p t)
  have hq : Regular E q := by
    rw [show q = fun t => insertArch ha j (p t) * fill ha j x 1 from
      funext fun t => fill_eq ha j x (p t)]
    exact (hp'.map _ (continuous_insertArch ha j)).mul (regular_const _)
  have h₁ := b.smooth.contMDiff.comp (hq.height _ S.hc)
  have h₂ := smooth_pull (p := fun t => S.retract (q t)) hf
    (hq.map ((Z.domain V j).subtype.comp S.retract) (continuous_subtype_val.comp S.continuous_retract))
  exact contDiff_mul.contMDiff.comp (h₁.prodMk_space h₂)

variable {g : G.ComponentPoints V j → ℂ}

private def archCenter (Z : GlobalCentralTorus G)
    (z : ∀ w : NumberField.InfinitePlace F, Z.LocalPoints (.inl w)) : Z.Points V
  | ⟨.inl w,_⟩ => z w
  | ⟨.inr _,_⟩ => 1

private theorem central_slice (Lv : TransferLevels G) (he : Central ζ j g)
    (x : G.ComponentPoints V j) (z : (Lv.tests ζ).infinite.Center) (a : Arch ha j) :
    g (fill ha j x ((Lv.tests ζ).infinite.translate (label ha j Lv ζ) z a)) =
      (Lv.tests ζ).infinite.multiplier z * g (fill ha j x a) := by
  let u := archCenter (V := V) Z z
  have eq : fill ha j x ((Lv.tests ζ).infinite.translate (label ha j Lv ζ) z a) =
      Z.embedAt V j u * fill ha j x a := by
    funext v
    rcases v with ⟨w|p,h⟩
    · rfl
    · let v : V := ⟨Sum.inr p,h⟩
      change x v = (GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed (j v))) 1 * x v
      rw [map_one,one_mul]
  rw [eq,he,← Units.val_inv_eq_inv_val]
  congr 1
  change ((∏ v : V, ζ.localCharacter v.val (u v))⁻¹ : ℂˣ).val = _
  rw [← Finset.prod_inv_distrib,Units.coe_prod,
    LocalLabels.prod_places ha (fun v : V => ((ζ.localCharacter v.val (u v))⁻¹ : ℂˣ).val)]
  have ht : ∀ p : ↥V.toRight,
      ((ζ.localCharacter (.inr p.val) (u ⟨.inr p.val,Finset.mem_toRight.mp p.property⟩))⁻¹ : ℂˣ).val = 1 := by
    intro p
    change ((ζ.localCharacter (.inr p.val) 1)⁻¹ : ℂˣ).val = 1
    simp
  rw [Finset.prod_eq_one (fun p _ => ht p)]
  exact mul_one _

/-- The archimedean restriction is a test on the entire infinite product. -/
theorem joint_test (hf : SmoothOnDomain Z V f) (hK : LocalLabels.ArchCompatible ha Lv K)
    (hk : K.FiniteType f) (he : Central ζ j g) (hg : g = b.extend (fun y => f ⟨j,y⟩))
    (C : Set (G.ComponentPoints V j)) (hc : IsCompact C)
    (hs : ∀ x, g x ≠ 0 → ∃ z, Z.embedAt V j z * x ∈ C) (x : G.ComponentPoints V j) :
    (fun a => g (fill ha j x a)) ∈ (Lv.tests ζ).infinite.componentTests (label ha j Lv ζ) := by
  have harch : Continuous (arch ha j) := continuous_pi fun w => continuous_apply _
  subst g
  refine ⟨smooth_slice ha b Lv ζ hf x, finite_slice ha b ζ hK hk x,
    central_slice ha Lv he x,_,hc.image harch,?_⟩
  intro a ha'
  obtain ⟨z,hz⟩ := hs _ ha'
  exact ⟨fun w => z ⟨Sum.inl w,ha w⟩,_,hz,rfl⟩

end Langlands.Stabilization.Ordinary.RealizedTests.Lift
